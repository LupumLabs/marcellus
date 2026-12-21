use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::de::{Error as _, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use crate::{CivilDate, EconomicPeriod, FirmId, KnowledgeTime, NonNegativeMoney, NormalizedPanel};

/// Maximum UTF-8 byte length admitted for [`LifecycleEvidence`].
pub const MAX_LIFECYCLE_EVIDENCE_LEN: usize = 128;

/// Maximum distinct firms admitted in one [`FirmLifecycleRegistry`].
pub const MAX_LIFECYCLE_FIRMS: usize = 16_384;

/// Maximum lifecycle revisions admitted for a single firm.
pub const MAX_LIFECYCLE_REVISIONS_PER_FIRM: usize = 64;

/// Maximum total revisions admitted in one [`FirmLifecycleRegistry`].
pub const MAX_LIFECYCLE_TOTAL_REVISIONS: usize = 131_072;

const BOUNDED_SEQ_INITIAL_CAP: usize = 4_096;

/// Bounded opaque provenance identifier citing the source filing, exchange
/// notice, or court docket that established a [`FirmLifecycleRevision`].
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct LifecycleEvidence(Box<str>);

impl fmt::Debug for LifecycleEvidence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("LifecycleEvidence(<redacted>)")
    }
}

impl LifecycleEvidence {
    /// Construct a validated [`LifecycleEvidence`] label.
    ///
    /// # Errors
    /// Returns [`InvalidLifecycleEvidence`] if `raw` is empty, exceeds
    /// [`MAX_LIFECYCLE_EVIDENCE_LEN`] bytes, contains leading/trailing
    /// whitespace, or contains non-ASCII or control characters.
    pub fn try_new(raw: impl Into<String>) -> Result<Self, InvalidLifecycleEvidence> {
        let s = raw.into();
        if s.is_empty() {
            return Err(InvalidLifecycleEvidence::Empty);
        }
        if s.len() > MAX_LIFECYCLE_EVIDENCE_LEN {
            return Err(InvalidLifecycleEvidence::TooLong {
                limit: MAX_LIFECYCLE_EVIDENCE_LEN,
            });
        }
        if s.trim().len() != s.len() {
            return Err(InvalidLifecycleEvidence::InvalidCharacter);
        }
        if !s.bytes().all(|b| (0x20..=0x7e).contains(&b)) {
            return Err(InvalidLifecycleEvidence::InvalidCharacter);
        }
        Ok(Self(s.into_boxed_str()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for LifecycleEvidence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for LifecycleEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = String::deserialize(deserializer)?;
        Self::try_new(raw).map_err(D::Error::custom)
    }
}

/// Why a [`LifecycleEvidence`] label was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidLifecycleEvidence {
    #[error("lifecycle evidence must not be empty")]
    Empty,
    #[error("lifecycle evidence exceeds the limit of {limit} bytes")]
    TooLong { limit: usize },
    #[error("lifecycle evidence must contain printable ASCII without leading or trailing spaces")]
    InvalidCharacter,
}

/// Exhaustive exit classification distinguishing distress-driven terminal
/// failures from non-distress corporate exits (buyouts, mergers, voluntary
/// deregistration).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DelistingReason {
    /// Court-supervised liquidation (for example Chapter 7 or equivalent).
    BankruptcyLiquidation,
    /// Court-supervised reorganization impairing or wiping out pre-petition equity.
    BankruptcyReorganization,
    /// Exchange delisting driven by insolvency, capital deficiency, or distress.
    DistressedDelisting,
    /// Acquired by or merged into another issuer without distress.
    MergerAcquisition,
    /// Taken private via buyout or tender offer without distress.
    GoingPrivate,
    /// Voluntary deregistration or listing withdrawal without distress.
    VoluntaryDelisting,
    /// Regulatory or compliance delisting not classified as insolvency.
    RegulatoryDelisting,
}

impl DelistingReason {
    /// Whether this exit represents a distress or insolvency tail event
    /// (`BankruptcyLiquidation`, `BankruptcyReorganization`, or
    /// `DistressedDelisting`).
    #[must_use]
    pub const fn is_distress_exit(self) -> bool {
        matches!(
            self,
            Self::BankruptcyLiquidation
                | Self::BankruptcyReorganization
                | Self::DistressedDelisting
        )
    }
}

/// Point-in-time issuer lifecycle state effective on `effective_date`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum FirmLifecycleState {
    /// Active reporting issuer eligible for point-in-time panels.
    Active { effective_date: CivilDate },
    /// Delisted or terminated issuer retained with explicit exit reason and
    /// optional per-share terminal recovery known at `observed_at`.
    Delisted {
        effective_date: CivilDate,
        reason: DelistingReason,
        terminal_recovery_per_share: Option<NonNegativeMoney>,
    },
}

impl<'de> Deserialize<'de> for FirmLifecycleState {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(field_identifier, rename_all = "snake_case")]
        enum Field {
            Status,
            EffectiveDate,
            Reason,
            TerminalRecoveryPerShare,
        }

        #[derive(Deserialize)]
        #[serde(rename_all = "snake_case")]
        enum StatusTag {
            Active,
            Delisted,
        }

        struct StateVisitor;

        impl<'de> Visitor<'de> for StateVisitor {
            type Value = FirmLifecycleState;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("a FirmLifecycleState map")
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: MapAccess<'de>,
            {
                let mut status: Option<StatusTag> = None;
                let mut effective_date: Option<CivilDate> = None;
                let mut reason: Option<DelistingReason> = None;
                let mut terminal_recovery: Option<Option<NonNegativeMoney>> = None;

                while let Some(key) = map.next_key::<Field>()? {
                    match key {
                        Field::Status => {
                            if status.is_some() {
                                return Err(A::Error::duplicate_field("status"));
                            }
                            status = Some(map.next_value()?);
                        }
                        Field::EffectiveDate => {
                            if effective_date.is_some() {
                                return Err(A::Error::duplicate_field("effective_date"));
                            }
                            effective_date = Some(map.next_value()?);
                        }
                        Field::Reason => {
                            if reason.is_some() {
                                return Err(A::Error::duplicate_field("reason"));
                            }
                            reason = Some(map.next_value()?);
                        }
                        Field::TerminalRecoveryPerShare => {
                            if terminal_recovery.is_some() {
                                return Err(A::Error::duplicate_field(
                                    "terminal_recovery_per_share",
                                ));
                            }
                            terminal_recovery = Some(map.next_value()?);
                        }
                    }
                }

                let status = status.ok_or_else(|| A::Error::missing_field("status"))?;
                let effective_date =
                    effective_date.ok_or_else(|| A::Error::missing_field("effective_date"))?;
                match status {
                    StatusTag::Active => {
                        if reason.is_some() || terminal_recovery.is_some() {
                            return Err(A::Error::custom(
                                "active lifecycle state does not admit reason or terminal_recovery_per_share",
                            ));
                        }
                        Ok(FirmLifecycleState::Active { effective_date })
                    }
                    StatusTag::Delisted => {
                        let reason = reason.ok_or_else(|| A::Error::missing_field("reason"))?;
                        Ok(FirmLifecycleState::Delisted {
                            effective_date,
                            reason,
                            terminal_recovery_per_share: terminal_recovery.flatten(),
                        })
                    }
                }
            }
        }

        deserializer.deserialize_map(StateVisitor)
    }
}

impl FirmLifecycleState {
    #[must_use]
    pub const fn effective_date(self) -> CivilDate {
        match self {
            Self::Active { effective_date } | Self::Delisted { effective_date, .. } => {
                effective_date
            }
        }
    }

    #[must_use]
    pub const fn is_active(self) -> bool {
        matches!(self, Self::Active { .. })
    }

    #[must_use]
    pub const fn is_delisted(self) -> bool {
        matches!(self, Self::Delisted { .. })
    }

    #[must_use]
    pub const fn delisting_reason(self) -> Option<DelistingReason> {
        match self {
            Self::Active { .. } => None,
            Self::Delisted { reason, .. } => Some(reason),
        }
    }

    #[must_use]
    pub const fn is_distress_exit(self) -> bool {
        match self {
            Self::Active { .. } => false,
            Self::Delisted { reason, .. } => reason.is_distress_exit(),
        }
    }

    #[must_use]
    pub const fn terminal_recovery_per_share(self) -> Option<NonNegativeMoney> {
        match self {
            Self::Active { .. } => None,
            Self::Delisted {
                terminal_recovery_per_share,
                ..
            } => terminal_recovery_per_share,
        }
    }
}

/// One bitemporal evidence-backed revision asserting an issuer's lifecycle
/// state on `state.effective_date()` as known at `observed_at`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FirmLifecycleRevision {
    firm: FirmId,
    observed_at: KnowledgeTime,
    state: FirmLifecycleState,
    evidence: LifecycleEvidence,
}

impl FirmLifecycleRevision {
    #[must_use]
    pub const fn new(
        firm: FirmId,
        observed_at: KnowledgeTime,
        state: FirmLifecycleState,
        evidence: LifecycleEvidence,
    ) -> Self {
        Self {
            firm,
            observed_at,
            state,
            evidence,
        }
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn observed_at(&self) -> KnowledgeTime {
        self.observed_at
    }

    #[must_use]
    pub const fn state(&self) -> FirmLifecycleState {
        self.state
    }

    #[must_use]
    pub const fn effective_date(&self) -> CivilDate {
        self.state.effective_date()
    }

    #[must_use]
    pub const fn evidence(&self) -> &LifecycleEvidence {
        &self.evidence
    }
}

/// Point-in-time survivorship and coverage audit comparing a cutoff-selected
/// [`NormalizedPanel`] against a [`FirmLifecycleRegistry`] strictly at
/// `panel.as_of()`.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct PanelSurvivorshipAudit {
    cutoff: KnowledgeTime,
    active_present_count: usize,
    active_missing_from_panel: Box<[FirmId]>,
    delisted_present_in_panel: Box<[FirmId]>,
    unregistered_in_panel: Box<[FirmId]>,
}

impl fmt::Debug for PanelSurvivorshipAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PanelSurvivorshipAudit")
            .field("cutoff", &self.cutoff)
            .field("active_present_count", &self.active_present_count)
            .field(
                "active_missing_count",
                &self.active_missing_from_panel.len(),
            )
            .field(
                "delisted_present_count",
                &self.delisted_present_in_panel.len(),
            )
            .field("unregistered_count", &self.unregistered_in_panel.len())
            .finish_non_exhaustive()
    }
}

impl PanelSurvivorshipAudit {
    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    /// Number of firms active at `cutoff` that are present in the panel.
    #[must_use]
    pub const fn active_present_count(&self) -> usize {
        self.active_present_count
    }

    /// Firms active at `cutoff` in the lifecycle registry but absent from the
    /// panel (for example dropped due to survivorship bias).
    #[must_use]
    pub fn active_missing_from_panel(&self) -> &[FirmId] {
        &self.active_missing_from_panel
    }

    /// Firms already delisted at `cutoff` that still appear in the panel.
    #[must_use]
    pub fn delisted_present_in_panel(&self) -> &[FirmId] {
        &self.delisted_present_in_panel
    }

    /// Firms appearing in the panel with no lifecycle status knowable at `cutoff`.
    #[must_use]
    pub fn unregistered_in_panel(&self) -> &[FirmId] {
        &self.unregistered_in_panel
    }

    /// Whether the panel contains every active registered firm at `cutoff`, no
    /// already-delisted firms, and no unregistered firms.
    #[must_use]
    pub const fn is_complete_and_clean(&self) -> bool {
        self.active_missing_from_panel.is_empty()
            && self.delisted_present_in_panel.is_empty()
            && self.unregistered_in_panel.is_empty()
    }
}

/// Canonical, bounded, bitemporal registry of firm lifecycle and delisting
/// revisions supporting point-in-time survivorship auditing and post-cutoff
/// terminal-outcome lookup without look-ahead leakage.
///
/// Bitemporal selection rule:
/// - For any query cutoff `T`, revisions with `observed_at > T` are invisible.
/// - For a given `(firm, effective_date)`, the winning claim at `T` is the
///   revision with the latest `observed_at <= T`.
/// - Point-in-time status at `T` (`status_as_of`) is the winning claim with
///   the latest `effective_date <= T.utc_date()`.
/// - Windowed exit lookup (`first_delisting_in_window`) inspects the winning
///   claims at `outcome_cutoff` across every `effective_date` in the window and
///   returns the earliest `Delisted` claim so subsequent bankruptcy emergence
///   cannot mask an in-window distress event, while same-date corrections
///   supersede erroneous filings.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct FirmLifecycleRegistry {
    revisions: Box<[FirmLifecycleRevision]>,
}

impl fmt::Debug for FirmLifecycleRegistry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FirmLifecycleRegistry")
            .field("revisions", &self.revisions.len())
            .finish_non_exhaustive()
    }
}

impl FirmLifecycleRegistry {
    /// Construct a validated, canonical [`FirmLifecycleRegistry`].
    ///
    /// Input order never determines precedence. Duplicate `(firm,
    /// effective_date, observed_at)` coordinates fail closed.
    ///
    /// # Errors
    /// Returns [`InvalidLifecycleRegistry`] if total revisions exceed
    /// [`MAX_LIFECYCLE_TOTAL_REVISIONS`], distinct firms exceed
    /// [`MAX_LIFECYCLE_FIRMS`], per-firm revisions exceed
    /// [`MAX_LIFECYCLE_REVISIONS_PER_FIRM`], or two revisions for the same
    /// `(firm, effective_date)` share the same `observed_at`.
    pub fn try_new(
        revisions: impl IntoIterator<Item = FirmLifecycleRevision>,
    ) -> Result<Self, InvalidLifecycleRegistry> {
        let iter = revisions.into_iter();
        let initial_cap = iter
            .size_hint()
            .0
            .min(BOUNDED_SEQ_INITIAL_CAP)
            .min(MAX_LIFECYCLE_TOTAL_REVISIONS);
        let mut collected = Vec::with_capacity(initial_cap);
        for rev in iter {
            if collected.len() >= MAX_LIFECYCLE_TOTAL_REVISIONS {
                return Err(InvalidLifecycleRegistry::TooManyRevisions {
                    limit: MAX_LIFECYCLE_TOTAL_REVISIONS,
                });
            }
            collected.push(rev);
        }

        collected.sort_by(|a, b| {
            a.firm
                .cmp(&b.firm)
                .then_with(|| a.effective_date().cmp(&b.effective_date()))
                .then_with(|| a.observed_at.cmp(&b.observed_at))
        });

        let mut distinct_firms = 0_usize;
        let mut firm_rev_count = 0_usize;
        let mut prev_firm: Option<&FirmId> = None;
        let mut prev_key: Option<(&FirmId, CivilDate, KnowledgeTime)> = None;

        for rev in &collected {
            let key = (&rev.firm, rev.effective_date(), rev.observed_at);
            if prev_key == Some(key) {
                return Err(InvalidLifecycleRegistry::DuplicateRevisionTimestamp {
                    firm: rev.firm.clone(),
                    effective_date: rev.effective_date(),
                    observed_at: rev.observed_at,
                });
            }
            prev_key = Some(key);

            if prev_firm == Some(&rev.firm) {
                firm_rev_count += 1;
            } else {
                distinct_firms += 1;
                if distinct_firms > MAX_LIFECYCLE_FIRMS {
                    return Err(InvalidLifecycleRegistry::TooManyFirms {
                        limit: MAX_LIFECYCLE_FIRMS,
                    });
                }
                firm_rev_count = 1;
                prev_firm = Some(&rev.firm);
            }
            if firm_rev_count > MAX_LIFECYCLE_REVISIONS_PER_FIRM {
                return Err(InvalidLifecycleRegistry::TooManyFirmRevisions {
                    firm: rev.firm.clone(),
                    limit: MAX_LIFECYCLE_REVISIONS_PER_FIRM,
                });
            }
        }

        Ok(Self {
            revisions: collected.into_boxed_slice(),
        })
    }

    #[must_use]
    pub fn revisions(&self) -> &[FirmLifecycleRevision] {
        &self.revisions
    }

    fn firm_slice(&self, firm: &FirmId) -> &[FirmLifecycleRevision] {
        let start = self.revisions.partition_point(|r| r.firm() < firm);
        let end = start + self.revisions[start..].partition_point(|r| r.firm() == firm);
        &self.revisions[start..end]
    }

    /// Resolve a firm's point-in-time lifecycle revision at `cutoff`, ignoring
    /// any revision with `observed_at > cutoff` or `effective_date > cutoff.utc_date()`.
    #[must_use]
    pub fn status_as_of(
        &self,
        firm: &FirmId,
        cutoff: KnowledgeTime,
    ) -> Option<&FirmLifecycleRevision> {
        let cutoff_date = cutoff.utc_date();
        let slice = self.firm_slice(firm);
        // Revisions for one firm are sorted by (effective_date, observed_at).
        // The last revision matching observed_at <= cutoff and effective_date <= cutoff_date
        // has the maximum effective_date and, within that date, the maximum observed_at.
        slice
            .iter()
            .rev()
            .find(|rev| rev.observed_at() <= cutoff && rev.effective_date() <= cutoff_date)
    }

    /// Return all registered firms whose point-in-time status at `cutoff` is
    /// [`FirmLifecycleState::Active`], in canonical `FirmId` order.
    #[must_use]
    pub fn active_firms_as_of(&self, cutoff: KnowledgeTime) -> Vec<&FirmId> {
        let mut active = Vec::new();
        self.visit_firm_slices(|slice| {
            let cutoff_date = cutoff.utc_date();
            if let Some(rev) = slice
                .iter()
                .rev()
                .find(|r| r.observed_at() <= cutoff && r.effective_date() <= cutoff_date)
                && rev.state().is_active()
            {
                active.push(rev.firm());
            }
        });
        active
    }

    /// Return the point-in-time [`FirmLifecycleRevision`] for every registered
    /// firm whose status at `cutoff` is [`FirmLifecycleState::Delisted`], in
    /// canonical `FirmId` order.
    #[must_use]
    pub fn delisted_firms_as_of(&self, cutoff: KnowledgeTime) -> Vec<&FirmLifecycleRevision> {
        let mut delisted = Vec::new();
        self.visit_firm_slices(|slice| {
            let cutoff_date = cutoff.utc_date();
            if let Some(rev) = slice
                .iter()
                .rev()
                .find(|r| r.observed_at() <= cutoff && r.effective_date() <= cutoff_date)
                && rev.state().is_delisted()
            {
                delisted.push(rev);
            }
        });
        delisted
    }

    /// Find the earliest realized winning [`FirmLifecycleState::Delisted`]
    /// claim for `firm` whose `effective_date` falls within `window`
    /// (`[start, end]`) and on or before `outcome_cutoff.utc_date()`, using
    /// only revisions with `observed_at <= outcome_cutoff`.
    ///
    /// Advance notices whose `effective_date` lies after
    /// `outcome_cutoff.utc_date()` are excluded because the exit has not yet
    /// occurred at `outcome_cutoff`. For each distinct `effective_date`,
    /// same-date corrections are resolved by latest `observed_at <=
    /// outcome_cutoff` first, so an erroneous delisting later corrected on the
    /// same effective date is excluded while a real bankruptcy followed by
    /// later emergence is retained.
    #[must_use]
    pub fn first_delisting_in_window(
        &self,
        firm: &FirmId,
        window: EconomicPeriod,
        outcome_cutoff: KnowledgeTime,
    ) -> Option<&FirmLifecycleRevision> {
        let cutoff_date = outcome_cutoff.utc_date();
        let slice = self.firm_slice(firm);
        let mut idx = 0_usize;
        while idx < slice.len() {
            let eff_date = slice[idx].effective_date();
            let mut group_end = idx + 1;
            while group_end < slice.len() && slice[group_end].effective_date() == eff_date {
                group_end += 1;
            }
            if eff_date >= window.start() && eff_date <= window.end() && eff_date <= cutoff_date {
                // Within one effective_date group, revisions are sorted by ascending observed_at.
                if let Some(winner) = slice[idx..group_end]
                    .iter()
                    .rev()
                    .find(|rev| rev.observed_at() <= outcome_cutoff)
                    && winner.state().is_delisted()
                {
                    return Some(winner);
                }
            }
            idx = group_end;
        }
        None
    }

    /// Audit a cutoff-selected [`NormalizedPanel`] for survivorship omissions,
    /// stale delisted issuers, and unregistered issuers strictly at
    /// `panel.as_of()`.
    #[must_use]
    pub fn audit_panel_survivorship(&self, panel: &NormalizedPanel) -> PanelSurvivorshipAudit {
        let cutoff = panel.as_of();
        let panel_firms: BTreeSet<&FirmId> = panel
            .observations()
            .map(|obs| obs.coordinate().firm())
            .collect();

        let mut registry_status: BTreeMap<&FirmId, FirmLifecycleState> = BTreeMap::new();
        self.visit_firm_slices(|slice| {
            let cutoff_date = cutoff.utc_date();
            if let Some(rev) = slice
                .iter()
                .rev()
                .find(|r| r.observed_at() <= cutoff && r.effective_date() <= cutoff_date)
            {
                registry_status.insert(rev.firm(), rev.state());
            }
        });

        let mut active_present_count = 0_usize;
        let mut active_missing = Vec::new();
        for (&firm, &state) in &registry_status {
            if state.is_active() {
                if panel_firms.contains(firm) {
                    active_present_count += 1;
                } else {
                    active_missing.push(firm.clone());
                }
            }
        }

        let mut delisted_present = Vec::new();
        let mut unregistered = Vec::new();
        for &firm in &panel_firms {
            match registry_status.get(firm) {
                Some(state) if state.is_delisted() => delisted_present.push(firm.clone()),
                None => unregistered.push(firm.clone()),
                Some(_) => {}
            }
        }

        PanelSurvivorshipAudit {
            cutoff,
            active_present_count,
            active_missing_from_panel: active_missing.into_boxed_slice(),
            delisted_present_in_panel: delisted_present.into_boxed_slice(),
            unregistered_in_panel: unregistered.into_boxed_slice(),
        }
    }

    fn visit_firm_slices<'a>(&'a self, mut visit: impl FnMut(&'a [FirmLifecycleRevision])) {
        let mut idx = 0_usize;
        while idx < self.revisions.len() {
            let firm = self.revisions[idx].firm();
            let mut end = idx + 1;
            while end < self.revisions.len() && self.revisions[end].firm() == firm {
                end += 1;
            }
            visit(&self.revisions[idx..end]);
            idx = end;
        }
    }
}

impl<'de> Deserialize<'de> for FirmLifecycleRegistry {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawRegistry {
            #[serde(deserialize_with = "deserialize_bounded_revisions")]
            revisions: Vec<FirmLifecycleRevision>,
        }
        let raw = RawRegistry::deserialize(deserializer)?;
        Self::try_new(raw.revisions).map_err(D::Error::custom)
    }
}

fn deserialize_bounded_revisions<'de, D>(
    deserializer: D,
) -> Result<Vec<FirmLifecycleRevision>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedRevisionsVisitor;

    impl<'de> Visitor<'de> for BoundedRevisionsVisitor {
        type Value = Vec<FirmLifecycleRevision>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                formatter,
                "a sequence of at most {MAX_LIFECYCLE_TOTAL_REVISIONS} lifecycle revisions"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let cap = seq
                .size_hint()
                .unwrap_or(0)
                .min(BOUNDED_SEQ_INITIAL_CAP)
                .min(MAX_LIFECYCLE_TOTAL_REVISIONS);
            let mut out = Vec::with_capacity(cap);
            while let Some(rev) = seq.next_element::<FirmLifecycleRevision>()? {
                if out.len() == MAX_LIFECYCLE_TOTAL_REVISIONS {
                    return Err(A::Error::custom(format!(
                        "lifecycle revisions exceed limit of {MAX_LIFECYCLE_TOTAL_REVISIONS}"
                    )));
                }
                out.push(rev);
            }
            Ok(out)
        }
    }

    deserializer.deserialize_seq(BoundedRevisionsVisitor)
}

/// Why a [`FirmLifecycleRegistry`] could not be constructed.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidLifecycleRegistry {
    #[error("lifecycle revisions exceed the limit of {limit}")]
    TooManyRevisions { limit: usize },
    #[error("distinct lifecycle firms exceed the limit of {limit}")]
    TooManyFirms { limit: usize },
    #[error("firm {:?} exceeds the limit of {limit} lifecycle revisions", firm.as_str())]
    TooManyFirmRevisions { firm: FirmId, limit: usize },
    #[error(
        "duplicate lifecycle revision timestamp for firm {:?} on effective date {effective_date} at {observed_at}",
        firm.as_str()
    )]
    DuplicateRevisionTimestamp {
        firm: FirmId,
        effective_date: CivilDate,
        observed_at: KnowledgeTime,
    },
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;
    use crate::{Currency, Money, Month};

    fn firm(id: &str) -> FirmId {
        FirmId::new(id).unwrap()
    }

    fn ev(label: &str) -> LifecycleEvidence {
        LifecycleEvidence::try_new(label).unwrap()
    }

    fn kt(ts: &str) -> KnowledgeTime {
        ts.parse().unwrap()
    }

    fn civil(year: u16, month: u8, day: u8) -> CivilDate {
        CivilDate::new(year, Month::new(month).unwrap(), day).unwrap()
    }

    #[test]
    fn lifecycle_evidence_and_state_validate_strictly_on_construction_and_serde() {
        assert_eq!(
            LifecycleEvidence::try_new(""),
            Err(InvalidLifecycleEvidence::Empty)
        );
        assert_eq!(
            LifecycleEvidence::try_new(" leading"),
            Err(InvalidLifecycleEvidence::InvalidCharacter)
        );
        assert_eq!(
            LifecycleEvidence::try_new("a\nb"),
            Err(InvalidLifecycleEvidence::InvalidCharacter)
        );
        assert_eq!(
            LifecycleEvidence::try_new("a".repeat(MAX_LIFECYCLE_EVIDENCE_LEN + 1)),
            Err(InvalidLifecycleEvidence::TooLong {
                limit: MAX_LIFECYCLE_EVIDENCE_LEN
            })
        );
        assert!(serde_json::from_str::<LifecycleEvidence>("\"\"").is_err());

        assert!(DelistingReason::BankruptcyLiquidation.is_distress_exit());
        assert!(DelistingReason::BankruptcyReorganization.is_distress_exit());
        assert!(DelistingReason::DistressedDelisting.is_distress_exit());
        assert!(!DelistingReason::MergerAcquisition.is_distress_exit());
        assert!(!DelistingReason::GoingPrivate.is_distress_exit());
        assert!(!DelistingReason::VoluntaryDelisting.is_distress_exit());
        assert!(!DelistingReason::RegulatoryDelisting.is_distress_exit());

        // Unknown fields fail closed on FirmLifecycleState.
        assert!(
            serde_json::from_str::<FirmLifecycleState>(
                r#"{"status":"active","effective_date":"2024-01-01","extra":1}"#
            )
            .is_err()
        );
    }

    #[test]
    #[allow(clippy::too_many_lines)]
    fn bitemporal_registry_enforces_causality_advance_notices_corrections_and_window_exits() {
        let f_bankrupt = firm("firm-distress");
        let f_merger = firm("firm-merger");
        let f_corrected = firm("firm-corrected");

        let recovery =
            NonNegativeMoney::try_from(Money::new(Decimal::new(150, 2), Currency::USD)).unwrap();

        let revisions = [
            // f_bankrupt: active 2020, retroactive bankruptcy effective 2025-05-01 filed 2025-07-01,
            // then emerged active 2026-06-01.
            FirmLifecycleRevision::new(
                f_bankrupt.clone(),
                kt("2020-01-02T00:00:00Z"),
                FirmLifecycleState::Active {
                    effective_date: civil(2020, 1, 1),
                },
                ev("ipo-filing"),
            ),
            FirmLifecycleRevision::new(
                f_bankrupt.clone(),
                kt("2025-07-01T00:00:00Z"),
                FirmLifecycleState::Delisted {
                    effective_date: civil(2025, 5, 1),
                    reason: DelistingReason::BankruptcyReorganization,
                    terminal_recovery_per_share: Some(recovery),
                },
                ev("court-docket:ch11-2025"),
            ),
            FirmLifecycleRevision::new(
                f_bankrupt.clone(),
                kt("2026-06-02T00:00:00Z"),
                FirmLifecycleState::Active {
                    effective_date: civil(2026, 6, 1),
                },
                ev("relisting:2026"),
            ),
            // f_merger: active 2020, advance Form 25 filed 2025-06-01 effective 2025-06-15.
            FirmLifecycleRevision::new(
                f_merger.clone(),
                kt("2020-01-02T00:00:00Z"),
                FirmLifecycleState::Active {
                    effective_date: civil(2020, 1, 1),
                },
                ev("ipo-filing"),
            ),
            FirmLifecycleRevision::new(
                f_merger.clone(),
                kt("2025-06-01T00:00:00Z"),
                FirmLifecycleState::Delisted {
                    effective_date: civil(2025, 6, 15),
                    reason: DelistingReason::MergerAcquisition,
                    terminal_recovery_per_share: None,
                },
                ev("sec-form-25:merger"),
            ),
            // f_corrected: erroneous delisting on 2025-04-01 corrected back to Active on 2025-04-05.
            FirmLifecycleRevision::new(
                f_corrected.clone(),
                kt("2025-04-01T12:00:00Z"),
                FirmLifecycleState::Delisted {
                    effective_date: civil(2025, 4, 1),
                    reason: DelistingReason::DistressedDelisting,
                    terminal_recovery_per_share: None,
                },
                ev("erroneous-feed"),
            ),
            FirmLifecycleRevision::new(
                f_corrected.clone(),
                kt("2025-04-05T12:00:00Z"),
                FirmLifecycleState::Active {
                    effective_date: civil(2025, 4, 1),
                },
                ev("exchange-correction"),
            ),
        ];

        let registry = FirmLifecycleRegistry::try_new(revisions).unwrap();

        // Retroactive bankruptcy is invisible before observed_at (2025-07-01): Causal Leakage Law!
        assert!(
            registry
                .status_as_of(&f_bankrupt, kt("2025-06-01T00:00:00Z"))
                .unwrap()
                .state()
                .is_active()
        );
        let delisted_2025 = registry
            .status_as_of(&f_bankrupt, kt("2025-07-01T00:00:00Z"))
            .unwrap();
        assert!(delisted_2025.state().is_distress_exit());
        assert_eq!(
            delisted_2025.state().terminal_recovery_per_share(),
            Some(recovery)
        );

        // Advance Form 25 notice (filed Jun 1, effective Jun 15) keeps firm Active on Jun 5
        // and is not yet a realized exit in window at outcome_cutoff Jun 5, then becomes
        // Delisted on Jun 20.
        assert!(
            registry
                .status_as_of(&f_merger, kt("2025-06-05T00:00:00Z"))
                .unwrap()
                .state()
                .is_active()
        );
        let win_2025 = EconomicPeriod::new(civil(2025, 1, 1), civil(2025, 12, 31)).unwrap();
        assert_eq!(
            registry.first_delisting_in_window(&f_merger, win_2025, kt("2025-06-05T00:00:00Z")),
            None
        );
        assert_eq!(
            registry
                .first_delisting_in_window(&f_merger, win_2025, kt("2025-06-20T00:00:00Z"))
                .unwrap()
                .state()
                .delisting_reason(),
            Some(DelistingReason::MergerAcquisition)
        );
        assert_eq!(
            registry
                .status_as_of(&f_merger, kt("2025-06-20T00:00:00Z"))
                .unwrap()
                .state()
                .delisting_reason(),
            Some(DelistingReason::MergerAcquisition)
        );

        // Windowed exit lookup preserves the 2025-05-01 bankruptcy even after 2026 emergence,
        // while same-date correction clears f_corrected's erroneous delisting!
        let window = EconomicPeriod::new(civil(2025, 1, 1), civil(2026, 12, 31)).unwrap();
        let in_win = registry
            .first_delisting_in_window(&f_bankrupt, window, kt("2027-01-01T00:00:00Z"))
            .unwrap();
        assert_eq!(in_win.effective_date(), civil(2025, 5, 1));
        assert!(in_win.state().is_distress_exit());
        assert_eq!(
            registry.first_delisting_in_window(&f_corrected, window, kt("2027-01-01T00:00:00Z")),
            None
        );

        // JSON round-trip preserves exact registry equality.
        let json = serde_json::to_string(&registry).unwrap();
        let roundtrip: FirmLifecycleRegistry = serde_json::from_str(&json).unwrap();
        assert_eq!(roundtrip, registry);
    }

    #[test]
    fn registry_rejects_duplicate_timestamps_and_is_order_independent() {
        let f = firm("firm-dup");
        let r1 = FirmLifecycleRevision::new(
            f.clone(),
            kt("2025-01-01T00:00:00Z"),
            FirmLifecycleState::Active {
                effective_date: civil(2025, 1, 1),
            },
            ev("source-a"),
        );
        let r2 = FirmLifecycleRevision::new(
            f,
            kt("2025-01-01T00:00:00Z"),
            FirmLifecycleState::Delisted {
                effective_date: civil(2025, 1, 1),
                reason: DelistingReason::VoluntaryDelisting,
                terminal_recovery_per_share: None,
            },
            ev("source-b"),
        );
        assert!(matches!(
            FirmLifecycleRegistry::try_new([r1, r2]),
            Err(InvalidLifecycleRegistry::DuplicateRevisionTimestamp { .. })
        ));
    }

    struct UnknownKeyPoisonMap;
    impl<'de> MapAccess<'de> for UnknownKeyPoisonMap {
        type Error = serde::de::value::Error;

        fn next_key_seed<K>(&mut self, seed: K) -> Result<Option<K::Value>, Self::Error>
        where
            K: serde::de::DeserializeSeed<'de>,
        {
            seed.deserialize(serde::de::value::StrDeserializer::new("unknown_huge_field"))
                .map(Some)
        }

        fn next_value_seed<V>(&mut self, _seed: V) -> Result<V::Value, Self::Error>
        where
            V: serde::de::DeserializeSeed<'de>,
        {
            panic!("unknown field value must never be consumed or buffered");
        }
    }

    struct PoisonMapDeserializer;
    impl<'de> Deserializer<'de> for PoisonMapDeserializer {
        type Error = serde::de::value::Error;

        fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
        where
            V: Visitor<'de>,
        {
            visitor.visit_map(UnknownKeyPoisonMap)
        }

        serde::forward_to_deserialize_any! {
            bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
            bytes byte_buf option unit unit_struct newtype_struct seq tuple
            tuple_struct map struct enum identifier ignored_any
        }
    }

    #[test]
    fn debug_redacts_evidence_errors_escape_control_chars_and_state_rejects_unknown_field_early() {
        let secret = "court-docket:secret-case-999";
        let f = firm("firm-redact");
        let evidence = ev(secret);
        let rev = FirmLifecycleRevision::new(
            f.clone(),
            kt("2025-01-01T00:00:00Z"),
            FirmLifecycleState::Active {
                effective_date: civil(2025, 1, 1),
            },
            evidence.clone(),
        );
        let reg = FirmLifecycleRegistry::try_new([rev.clone()]).unwrap();

        // Redacted Debug on LifecycleEvidence, FirmLifecycleRevision, and summary-only Registry.
        assert!(!format!("{evidence:?}").contains(secret));
        assert!(!format!("{rev:?}").contains(secret));
        assert!(!format!("{reg:?}").contains(secret));
        assert!(format!("{reg:?}").contains("revisions: 1"));

        // Control characters in FirmId are escaped in error Display messages.
        let weird_firm = firm("bad\n\x1b[31mfirm");
        let dup_a = FirmLifecycleRevision::new(
            weird_firm.clone(),
            kt("2025-01-01T00:00:00Z"),
            FirmLifecycleState::Active {
                effective_date: civil(2025, 1, 1),
            },
            ev("a"),
        );
        let dup_b = FirmLifecycleRevision::new(
            weird_firm,
            kt("2025-01-01T00:00:00Z"),
            FirmLifecycleState::Active {
                effective_date: civil(2025, 1, 1),
            },
            ev("b"),
        );
        let err_msg = FirmLifecycleRegistry::try_new([dup_a, dup_b])
            .unwrap_err()
            .to_string();
        assert!(!err_msg.contains('\n') && !err_msg.contains('\x1b'));

        // Streaming MapAccess: unknown key on FirmLifecycleState is rejected BEFORE reading its value.
        assert!(FirmLifecycleState::deserialize(PoisonMapDeserializer).is_err());

        // Active state rejects delisted-only fields; enumerations match status_as_of;
        // per-firm revision cap rejects MAX_LIFECYCLE_REVISIONS_PER_FIRM + 1.
        assert!(
            serde_json::from_str::<FirmLifecycleState>(
                r#"{"status":"active","effective_date":"2024-01-01","reason":"going_private"}"#
            )
            .is_err()
        );
        assert_eq!(reg.active_firms_as_of(kt("2025-01-01T00:00:00Z")), vec![&f]);
        assert_eq!(
            reg.delisted_firms_as_of(kt("2025-01-01T00:00:00Z")).len(),
            0
        );

        let too_many: Vec<FirmLifecycleRevision> = (0..=MAX_LIFECYCLE_REVISIONS_PER_FIRM)
            .map(|i| {
                let ts = format!("2025-01-01T00:00:{:02}.{:03}Z", i / 10, (i % 10) * 100);
                FirmLifecycleRevision::new(
                    f.clone(),
                    kt(&ts),
                    FirmLifecycleState::Active {
                        effective_date: civil(2025, 1, 1),
                    },
                    ev("cap-test"),
                )
            })
            .collect();
        assert!(matches!(
            FirmLifecycleRegistry::try_new(too_many),
            Err(InvalidLifecycleRegistry::TooManyFirmRevisions {
                limit: MAX_LIFECYCLE_REVISIONS_PER_FIRM,
                ..
            })
        ));
    }

    proptest! {
        #[test]
        fn post_cutoff_lifecycle_revisions_never_perturb_historical_status(
            seed_day in 1_u8..=28,
            is_distress in any::<bool>(),
        ) {
            let f = firm("firm-causal");
            let base = FirmLifecycleRevision::new(
                f.clone(),
                kt("2022-01-01T00:00:00Z"),
                FirmLifecycleState::Active {
                    effective_date: civil(2022, 1, 1),
                },
                ev("initial"),
            );
            let future = FirmLifecycleRevision::new(
                f.clone(),
                kt("2026-03-01T00:00:00Z"),
                FirmLifecycleState::Delisted {
                    effective_date: civil(2023, 6, seed_day),
                    reason: if is_distress {
                        DelistingReason::BankruptcyLiquidation
                    } else {
                        DelistingReason::MergerAcquisition
                    },
                    terminal_recovery_per_share: None,
                },
                ev("future-filing"),
            );
            let cutoff = kt("2025-12-31T23:59:59Z");
            let reg_without = FirmLifecycleRegistry::try_new([base.clone()]).unwrap();
            let reg_with_fwd = FirmLifecycleRegistry::try_new([base.clone(), future.clone()]).unwrap();
            let reg_with_rev = FirmLifecycleRegistry::try_new([future, base]).unwrap();

            prop_assert_eq!(reg_with_fwd.clone(), reg_with_rev);
            prop_assert_eq!(
                reg_without.status_as_of(&f, cutoff),
                reg_with_fwd.status_as_of(&f, cutoff)
            );
        }
    }
}

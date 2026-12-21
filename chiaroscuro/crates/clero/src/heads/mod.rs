use std::collections::BTreeMap;
use std::fmt;

use scuro::{
    CivilDate, Currency, EarningPowerCycle, EconomicPeriod, FirmAccountingArchetype,
    FirmArchetypeRegistry, FirmId, KnowledgeTime, NormalizationProfileId, TangibleAssetFloors,
    UnknownArchetypePolicy, VendorPeriodicity,
};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::{Binary64Scalar, FeaturePanel, LatentIntrinsicState};

pub(crate) mod extract;

#[cfg(test)]
pub(crate) mod tests;

/// Industry homogeneity regime governing how strongly peer-group comparisons
/// predict individual firm performance (Graham and Dodd, Ch. 49, pp. 667-668).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum PeerHomogeneity {
    Homogeneous,
    Intermediate,
    Heterogeneous,
    #[default]
    Unspecified,
}

/// Maximum byte length of a peer-homogeneity evidence identifier.
pub const MAX_PEER_EVIDENCE_BYTES: usize = 256;

/// Maximum byte length of a validated [`PeerGroupId`].
pub const MAX_PEER_GROUP_ID_BYTES: usize = 64;

/// Bounded, printable-ASCII identifier for a cutoff-evidenced peer group
/// (for example `"sic:5331"` or `"gics:201060"`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct PeerGroupId(String);

impl<'de> Deserialize<'de> for PeerGroupId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let raw = String::deserialize(deserializer)?;
        Self::try_new(raw).map_err(D::Error::custom)
    }
}

impl PeerGroupId {
    /// Validate a non-empty, printable-ASCII peer group identifier up to
    /// [`MAX_PEER_GROUP_ID_BYTES`] bytes.
    ///
    /// # Errors
    /// Returns [`CrossSectionMetadataError::InvalidPeerGroupId`] if empty,
    /// oversized, or containing non-printable or non-ASCII bytes.
    pub fn try_new(value: impl Into<String>) -> Result<Self, CrossSectionMetadataError> {
        let value = value.into();
        if value.is_empty()
            || value.len() > MAX_PEER_GROUP_ID_BYTES
            || !value.bytes().all(|b| (0x21..=0x7e).contains(&b))
        {
            return Err(CrossSectionMetadataError::InvalidPeerGroupId {
                limit: MAX_PEER_GROUP_ID_BYTES,
            });
        }
        Ok(Self(value))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Why a cutoff-evidenced peer-homogeneity revision was rejected.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CrossSectionMetadataError {
    #[error("peer-homogeneity evidence must be non-empty, printable, and at most {limit} bytes")]
    InvalidEvidence { limit: usize },
    #[error(
        "peer group id must be non-empty printable ASCII without whitespace and at most {limit} bytes"
    )]
    InvalidPeerGroupId { limit: usize },
    #[error("conflicting peer-homogeneity revision for {firm:?} at {observed_at}")]
    ConflictingRevision {
        firm: FirmId,
        observed_at: KnowledgeTime,
    },
}

/// One cutoff-evidenced peer-group homogeneity revision for a firm.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct PeerHomogeneityRevision {
    observed_at: KnowledgeTime,
    evidence: String,
    homogeneity: PeerHomogeneity,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    peer_group: Option<PeerGroupId>,
}

impl fmt::Debug for PeerHomogeneityRevision {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("PeerHomogeneityRevision")
            .field("observed_at", &self.observed_at)
            .field("homogeneity", &self.homogeneity)
            .field("peer_group", &self.peer_group)
            .finish_non_exhaustive()
    }
}

impl<'de> Deserialize<'de> for PeerHomogeneityRevision {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawPeerHomogeneityRevision {
            observed_at: KnowledgeTime,
            evidence: String,
            homogeneity: PeerHomogeneity,
            #[serde(default)]
            peer_group: Option<PeerGroupId>,
        }

        let raw = RawPeerHomogeneityRevision::deserialize(deserializer)?;
        let mut rev = Self::try_new(raw.observed_at, raw.evidence, raw.homogeneity)
            .map_err(D::Error::custom)?;
        if let Some(group) = raw.peer_group {
            rev = rev.with_peer_group(group);
        }
        Ok(rev)
    }
}

impl PeerHomogeneityRevision {
    /// Construct a validated peer-homogeneity revision bound to a knowledge time
    /// and provenance evidence identifier.
    ///
    /// # Errors
    /// Returns [`CrossSectionMetadataError::InvalidEvidence`] when `evidence` is
    /// empty, exceeds [`MAX_PEER_EVIDENCE_BYTES`], or contains ASCII control
    /// characters.
    pub fn try_new(
        observed_at: KnowledgeTime,
        evidence: impl Into<String>,
        homogeneity: PeerHomogeneity,
    ) -> Result<Self, CrossSectionMetadataError> {
        let evidence = evidence.into();
        if evidence.is_empty()
            || evidence.len() > MAX_PEER_EVIDENCE_BYTES
            || evidence.bytes().any(|b| b.is_ascii_control())
        {
            return Err(CrossSectionMetadataError::InvalidEvidence {
                limit: MAX_PEER_EVIDENCE_BYTES,
            });
        }
        Ok(Self {
            observed_at,
            evidence,
            homogeneity,
            peer_group: None,
        })
    }

    /// Attach an explicit cutoff-evidenced [`PeerGroupId`] to this revision for
    /// peer-group attention masking.
    #[must_use]
    pub fn with_peer_group(mut self, peer_group: PeerGroupId) -> Self {
        self.peer_group = Some(peer_group);
        self
    }

    #[must_use]
    pub const fn observed_at(&self) -> KnowledgeTime {
        self.observed_at
    }

    #[must_use]
    pub fn evidence(&self) -> &str {
        &self.evidence
    }

    #[must_use]
    pub const fn homogeneity(&self) -> PeerHomogeneity {
        self.homogeneity
    }

    #[must_use]
    pub const fn peer_group(&self) -> Option<&PeerGroupId> {
        self.peer_group.as_ref()
    }
}

/// Cutoff-selected peer-group homogeneity revision history per firm.
///
/// Queries resolve only revisions with `observed_at <= cutoff`, preventing
/// post-cutoff industry reclassifications from leaking into historical
/// encodings or digests.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct CrossSectionMetadata {
    revisions: BTreeMap<FirmId, BTreeMap<KnowledgeTime, PeerHomogeneityRevision>>,
    archetype_guard: Option<(FirmArchetypeRegistry, UnknownArchetypePolicy)>,
}

impl fmt::Debug for CrossSectionMetadata {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let total_revisions: usize = self.revisions.values().map(BTreeMap::len).sum();
        formatter
            .debug_struct("CrossSectionMetadata")
            .field("firms", &self.revisions.len())
            .field("revisions", &total_revisions)
            .field("has_archetype_guard", &self.archetype_guard.is_some())
            .finish_non_exhaustive()
    }
}

impl CrossSectionMetadata {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            revisions: BTreeMap::new(),
            archetype_guard: None,
        }
    }

    /// Attach a bitemporal [`FirmArchetypeRegistry`] and explicit
    /// [`UnknownArchetypePolicy`] so bank, insurer, or rejected-unknown firms
    /// cannot silently emit industrial asset floors or liquidity ratios.
    #[must_use]
    pub fn with_archetype_guard(
        mut self,
        registry: FirmArchetypeRegistry,
        unknown_policy: UnknownArchetypePolicy,
    ) -> Self {
        self.archetype_guard = Some((registry, unknown_policy));
        self
    }

    /// Record one evidenced peer-homogeneity revision for `firm`.
    ///
    /// # Errors
    /// Returns [`CrossSectionMetadataError::ConflictingRevision`] if a different
    /// revision is already recorded for `(firm, revision.observed_at())`.
    pub fn insert(
        &mut self,
        firm: FirmId,
        revision: PeerHomogeneityRevision,
    ) -> Result<(), CrossSectionMetadataError> {
        let entry = self
            .revisions
            .entry(firm.clone())
            .or_default()
            .entry(revision.observed_at());
        match entry {
            std::collections::btree_map::Entry::Vacant(slot) => {
                slot.insert(revision);
                Ok(())
            }
            std::collections::btree_map::Entry::Occupied(existing) => {
                if existing.get() == &revision {
                    Ok(())
                } else {
                    Err(CrossSectionMetadataError::ConflictingRevision {
                        firm,
                        observed_at: revision.observed_at(),
                    })
                }
            }
        }
    }

    /// Resolve the latest peer-homogeneity classification knowable at `cutoff`.
    #[must_use]
    pub fn homogeneity_at(&self, firm: &FirmId, cutoff: KnowledgeTime) -> PeerHomogeneity {
        self.revisions
            .get(firm)
            .and_then(|history| history.range(..=cutoff).next_back())
            .map_or(PeerHomogeneity::Unspecified, |(_, rev)| rev.homogeneity())
    }

    /// Resolve the latest peer-group identifier knowable at `cutoff`.
    #[must_use]
    pub fn peer_group_at(&self, firm: &FirmId, cutoff: KnowledgeTime) -> Option<&PeerGroupId> {
        self.revisions
            .get(firm)
            .and_then(|history| history.range(..=cutoff).next_back())
            .and_then(|(_, rev)| rev.peer_group())
    }

    /// Borrow the configured bitemporal archetype guard and unknown-archetype
    /// policy, if present.
    #[must_use]
    pub fn archetype_guard(&self) -> Option<(&FirmArchetypeRegistry, UnknownArchetypePolicy)> {
        self.archetype_guard
            .as_ref()
            .map(|(registry, policy)| (registry, *policy))
    }

    /// Resolve the bitemporal accounting archetype for `firm` effective on or
    /// before `as_of` and knowable by `cutoff`, when an archetype guard is
    /// configured.
    #[must_use]
    pub fn archetype_at(
        &self,
        firm: &FirmId,
        as_of: CivilDate,
        cutoff: KnowledgeTime,
    ) -> Option<FirmAccountingArchetype> {
        self.archetype_guard
            .as_ref()
            .and_then(|(registry, _)| registry.archetype_at(firm, as_of, cutoff))
    }

    /// Whether industrial asset floors and working-capital ratios are permitted
    /// for `firm` at `(as_of, cutoff)`.
    #[must_use]
    pub fn permits_industrial_floors(
        &self,
        firm: &FirmId,
        as_of: CivilDate,
        cutoff: KnowledgeTime,
    ) -> bool {
        match &self.archetype_guard {
            Some((registry, policy)) => {
                policy.permits_industrial_floors(registry.archetype_at(firm, as_of, cutoff))
            }
            None => true,
        }
    }
}

/// Structure head: balance-sheet liquidity, tangible asset floors, and capital
/// composition at the latest balance-sheet instant knowable by cutoff.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructureHeadFeatures {
    as_of: Option<CivilDate>,
    asset_floors: Option<TangibleAssetFloors>,
    current_ratio: Option<Binary64Scalar>,
    quick_ratio: Option<Binary64Scalar>,
    short_term_debt_to_current_liabilities: Option<Binary64Scalar>,
    total_debt_to_total_capital: Option<Binary64Scalar>,
    ncav_to_total_assets: Option<Binary64Scalar>,
    cash_asset_value_to_total_assets: Option<Binary64Scalar>,
}

impl StructureHeadFeatures {
    #[must_use]
    pub const fn as_of(&self) -> Option<CivilDate> {
        self.as_of
    }

    #[must_use]
    pub const fn asset_floors(&self) -> Option<&TangibleAssetFloors> {
        self.asset_floors.as_ref()
    }

    #[must_use]
    pub const fn current_ratio(&self) -> Option<Binary64Scalar> {
        self.current_ratio
    }

    #[must_use]
    pub const fn quick_ratio(&self) -> Option<Binary64Scalar> {
        self.quick_ratio
    }

    #[must_use]
    pub const fn short_term_debt_to_current_liabilities(&self) -> Option<Binary64Scalar> {
        self.short_term_debt_to_current_liabilities
    }

    #[must_use]
    pub const fn total_debt_to_total_capital(&self) -> Option<Binary64Scalar> {
        self.total_debt_to_total_capital
    }

    #[must_use]
    pub const fn ncav_to_total_assets(&self) -> Option<Binary64Scalar> {
        self.ncav_to_total_assets
    }

    #[must_use]
    pub const fn cash_asset_value_to_total_assets(&self) -> Option<Binary64Scalar> {
        self.cash_asset_value_to_total_assets
    }
}

/// Flow head: margins, depreciation realism, reinvestment, cash conversion,
/// and overall-basis senior coverage with qualitative deficit separation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FlowHeadFeatures {
    period: Option<EconomicPeriod>,
    operating_margin: Option<Binary64Scalar>,
    depreciation_to_net_ppe: Option<Binary64Scalar>,
    depreciation_to_revenue: Option<Binary64Scalar>,
    capex_to_depreciation: Option<Binary64Scalar>,
    cash_conversion: Option<Binary64Scalar>,
    is_operating_deficit: Option<bool>,
    senior_coverage_multiple: Option<Binary64Scalar>,
    senior_shortfall_to_capital: Option<Binary64Scalar>,
}

impl FlowHeadFeatures {
    #[must_use]
    pub const fn period(&self) -> Option<EconomicPeriod> {
        self.period
    }

    #[must_use]
    pub const fn operating_margin(&self) -> Option<Binary64Scalar> {
        self.operating_margin
    }

    #[must_use]
    pub const fn depreciation_to_net_ppe(&self) -> Option<Binary64Scalar> {
        self.depreciation_to_net_ppe
    }

    #[must_use]
    pub const fn depreciation_to_revenue(&self) -> Option<Binary64Scalar> {
        self.depreciation_to_revenue
    }

    #[must_use]
    pub const fn capex_to_depreciation(&self) -> Option<Binary64Scalar> {
        self.capex_to_depreciation
    }

    #[must_use]
    pub const fn cash_conversion(&self) -> Option<Binary64Scalar> {
        self.cash_conversion
    }

    #[must_use]
    pub const fn is_operating_deficit(&self) -> Option<bool> {
        self.is_operating_deficit
    }

    #[must_use]
    pub const fn senior_coverage_multiple(&self) -> Option<Binary64Scalar> {
        self.senior_coverage_multiple
    }

    #[must_use]
    pub const fn senior_shortfall_to_capital(&self) -> Option<Binary64Scalar> {
        self.senior_shortfall_to_capital
    }
}

/// Near-horizon head: recent operating momentum, working-capital quality
/// changes, and non-operating earnings contamination.
///
/// Uses the latest valid quarterly duration when valid quarterly durations are
/// present, and explicitly falls back to the latest valid annual duration when
/// no valid quarterly durations exist. Comparison deltas require an immediately
/// contiguous prior period (`prior.end().next_day() == Some(latest.start())`) so
/// missing-period gaps never alias consecutive-period changes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NearHorizonHeadFeatures {
    cadence: Option<VendorPeriodicity>,
    latest_period: Option<EconomicPeriod>,
    prior_period: Option<EconomicPeriod>,
    revenue_growth: Option<Binary64Scalar>,
    operating_margin_change: Option<Binary64Scalar>,
    inventory_to_revenue_change: Option<Binary64Scalar>,
    receivables_to_revenue_change: Option<Binary64Scalar>,
    non_operating_share_of_net_income: Option<Binary64Scalar>,
}

impl NearHorizonHeadFeatures {
    #[must_use]
    pub const fn cadence(&self) -> Option<VendorPeriodicity> {
        self.cadence
    }

    #[must_use]
    pub const fn latest_period(&self) -> Option<EconomicPeriod> {
        self.latest_period
    }

    #[must_use]
    pub const fn prior_period(&self) -> Option<EconomicPeriod> {
        self.prior_period
    }

    #[must_use]
    pub const fn revenue_growth(&self) -> Option<Binary64Scalar> {
        self.revenue_growth
    }

    #[must_use]
    pub const fn operating_margin_change(&self) -> Option<Binary64Scalar> {
        self.operating_margin_change
    }

    #[must_use]
    pub const fn inventory_to_revenue_change(&self) -> Option<Binary64Scalar> {
        self.inventory_to_revenue_change
    }

    #[must_use]
    pub const fn receivables_to_revenue_change(&self) -> Option<Binary64Scalar> {
        self.receivables_to_revenue_change
    }

    #[must_use]
    pub const fn non_operating_share_of_net_income(&self) -> Option<Binary64Scalar> {
        self.non_operating_share_of_net_income
    }
}

/// Cycle head: multi-year earning-power stability, deficit frequency, return
/// on total capital, and incremental return on reinvested capital.
///
/// When more than [`scuro::MAX_CYCLE_YEARS`] complete non-overlapping annual
/// observations exist, summarizes the trailing [`scuro::MAX_CYCLE_YEARS`]
/// observations ordered by period end date.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CycleHeadFeatures {
    observed_annual_periods: usize,
    cycle: Option<EarningPowerCycle>,
    deficit_year_fraction: Option<Binary64Scalar>,
    modal_stability_ratio: Option<Binary64Scalar>,
    average_return_on_total_capital: Option<Binary64Scalar>,
    incremental_return_on_reinvested_capital: Option<Binary64Scalar>,
}

impl CycleHeadFeatures {
    #[must_use]
    pub const fn observed_annual_periods(&self) -> usize {
        self.observed_annual_periods
    }

    #[must_use]
    pub const fn cycle(&self) -> Option<&EarningPowerCycle> {
        self.cycle.as_ref()
    }

    #[must_use]
    pub const fn deficit_year_fraction(&self) -> Option<Binary64Scalar> {
        self.deficit_year_fraction
    }

    #[must_use]
    pub const fn modal_stability_ratio(&self) -> Option<Binary64Scalar> {
        self.modal_stability_ratio
    }

    #[must_use]
    pub const fn average_return_on_total_capital(&self) -> Option<Binary64Scalar> {
        self.average_return_on_total_capital
    }

    #[must_use]
    pub const fn incremental_return_on_reinvested_capital(&self) -> Option<Binary64Scalar> {
        self.incremental_return_on_reinvested_capital
    }
}

/// Cross-section head: same-cutoff peer percentile ranks paired with
/// capital-structure-neutral return on total capital and industry homogeneity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CrossSectionHeadFeatures {
    peer_count: usize,
    peer_homogeneity: PeerHomogeneity,
    operating_margin_rank: Option<Binary64Scalar>,
    return_on_total_capital_rank: Option<Binary64Scalar>,
    current_ratio_rank: Option<Binary64Scalar>,
    debt_to_capital_rank: Option<Binary64Scalar>,
}

impl CrossSectionHeadFeatures {
    #[must_use]
    pub const fn peer_count(&self) -> usize {
        self.peer_count
    }

    #[must_use]
    pub const fn peer_homogeneity(&self) -> PeerHomogeneity {
        self.peer_homogeneity
    }

    #[must_use]
    pub const fn operating_margin_rank(&self) -> Option<Binary64Scalar> {
        self.operating_margin_rank
    }

    #[must_use]
    pub const fn return_on_total_capital_rank(&self) -> Option<Binary64Scalar> {
        self.return_on_total_capital_rank
    }

    #[must_use]
    pub const fn current_ratio_rank(&self) -> Option<Binary64Scalar> {
        self.current_ratio_rank
    }

    #[must_use]
    pub const fn debt_to_capital_rank(&self) -> Option<Binary64Scalar> {
        self.debt_to_capital_rank
    }
}

/// Regime head: reporting cadence coverage, collision provenance, and
/// vendor capture-age plumbing.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RegimeHeadFeatures {
    total_observations: usize,
    annual_observations: usize,
    quarterly_observations: usize,
    collision_resolved_observations: usize,
    canonical_metric_coverage: Binary64Scalar,
    mean_vendor_capture_age_days: Option<Binary64Scalar>,
    firm_archetype: Option<FirmAccountingArchetype>,
}

impl RegimeHeadFeatures {
    #[must_use]
    pub const fn total_observations(&self) -> usize {
        self.total_observations
    }

    #[must_use]
    pub const fn annual_observations(&self) -> usize {
        self.annual_observations
    }

    #[must_use]
    pub const fn quarterly_observations(&self) -> usize {
        self.quarterly_observations
    }

    #[must_use]
    pub const fn collision_resolved_observations(&self) -> usize {
        self.collision_resolved_observations
    }

    /// Fraction of the version-one 35-metric [`scuro::CanonicalFundamentalMetric::V1_ALL`]
    /// vocabulary observed with valid canonical units and signs, preserving
    /// compatibility with v1 `WorldModelCheckpoint` latent inputs.
    #[must_use]
    pub const fn canonical_metric_coverage(&self) -> Binary64Scalar {
        self.canonical_metric_coverage
    }

    /// Mean calendar days between each observation's economic period end and
    /// its vendor dataset capture timestamp (`observed_at`). Measures vendor
    /// capture age rather than original filing or first-public-availability
    /// delay: recapturing an unchanged multi-year dataset advances this value.
    #[must_use]
    pub const fn mean_vendor_capture_age_days(&self) -> Option<Binary64Scalar> {
        self.mean_vendor_capture_age_days
    }

    /// Cutoff-resolved [`FirmAccountingArchetype`] when an archetype guard was
    /// supplied on [`CrossSectionMetadata`].
    #[must_use]
    pub const fn firm_archetype(&self) -> Option<FirmAccountingArchetype> {
        self.firm_archetype
    }
}

/// Complete six-head causal feature snapshot for one firm at the panel cutoff.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SixHeadFirmSnapshot {
    firm: FirmId,
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    structure: StructureHeadFeatures,
    flow: FlowHeadFeatures,
    near_horizon: NearHorizonHeadFeatures,
    cycle: CycleHeadFeatures,
    cross_section: CrossSectionHeadFeatures,
    regime: RegimeHeadFeatures,
}

impl SixHeadFirmSnapshot {
    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn profile_id(&self) -> NormalizationProfileId {
        self.profile_id
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn structure(&self) -> &StructureHeadFeatures {
        &self.structure
    }

    #[must_use]
    pub const fn flow(&self) -> &FlowHeadFeatures {
        &self.flow
    }

    #[must_use]
    pub const fn near_horizon(&self) -> &NearHorizonHeadFeatures {
        &self.near_horizon
    }

    #[must_use]
    pub const fn cycle(&self) -> &CycleHeadFeatures {
        &self.cycle
    }

    #[must_use]
    pub const fn cross_section(&self) -> &CrossSectionHeadFeatures {
        &self.cross_section
    }

    #[must_use]
    pub const fn regime(&self) -> &RegimeHeadFeatures {
        &self.regime
    }
}

/// Deterministic six-head and latent encoding for every firm in a cutoff-
/// selected [`FeaturePanel`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SixHeadPanelEncoding {
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    snapshots: Box<[SixHeadFirmSnapshot]>,
    latent_states: Box<[LatentIntrinsicState]>,
}

impl SixHeadPanelEncoding {
    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn profile_id(&self) -> NormalizationProfileId {
        self.profile_id
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn snapshots(&self) -> &[SixHeadFirmSnapshot] {
        &self.snapshots
    }

    #[must_use]
    pub fn latent_states(&self) -> &[LatentIntrinsicState] {
        &self.latent_states
    }

    #[must_use]
    pub fn snapshot_for(&self, firm: &FirmId) -> Option<&SixHeadFirmSnapshot> {
        self.snapshots
            .binary_search_by(|snap| snap.firm.cmp(firm))
            .ok()
            .map(|idx| &self.snapshots[idx])
    }

    #[must_use]
    pub fn latent_state_for(&self, firm: &FirmId) -> Option<&LatentIntrinsicState> {
        self.latent_states
            .binary_search_by(|state| state.firm().cmp(firm))
            .ok()
            .map(|idx| &self.latent_states[idx])
    }
}

/// Deterministic, causally masked six-head fundamental encoder.
///
/// Accepts only a cutoff-selected [`FeaturePanel`], making look-ahead across
/// [`KnowledgeTime`] structurally impossible from outside `clero`.
pub struct SixHeadEncoder;

impl SixHeadEncoder {
    /// Encode all firms in `panel` into six-head feature snapshots and fused
    /// latent states.
    #[must_use]
    pub fn encode(
        panel: &FeaturePanel<'_>,
        metadata: &CrossSectionMetadata,
    ) -> SixHeadPanelEncoding {
        extract::encode_panel(panel, metadata)
    }
}

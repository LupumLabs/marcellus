use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use num_bigint::{BigInt, BigUint};
use num_traits::{Signed, Zero};
use scuro::{
    CanonicalFundamentalMetric, CivilDate, Currency, Decimal, EconomicPeriod, EconomicTime,
    FirmAccountingArchetype, FirmId, KnowledgeTime, MAX_ANNUAL_PERIOD_DAYS, MAX_CYCLE_YEARS,
    MIN_ANNUAL_PERIOD_DAYS, MetricTemporalShape, Money, NonNegativeMoney, NormalizationProfileId,
    NormalizedObservation, VendorPeriodicity,
};
use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::heads::extract::{
    compute_partitioned_percentile_ranks, is_valid_canonical_observation, resolve_period_cadence,
};
use crate::numeric_kernel::{
    SignedWide, signed_wide_ratio_diff_to_binary64, signed_wide_ratio_to_binary64,
};
use crate::{
    Binary64Scalar, CrossSectionMetadata, FeaturePanel, LatentFeatureSlot, SixHeadEncoder,
    SixHeadFirmSnapshot,
};

/// Schema version tag baked into [`LatentStateDigestV2`] so v1 and v2 latent
/// states cannot collide or silently feed incompatible model checkpoints.
pub const V2_FEATURE_SCHEMA_VERSION: u32 = 2;

/// Total signal slots across all six heads in [`LatentIntrinsicStateV2`].
pub const V2_LATENT_SIGNAL_SLOTS: usize = 61;

/// Fused value+mask vector length (`2 * V2_LATENT_SIGNAL_SLOTS`).
pub const V2_FUSED_LATENT_DIM: usize = V2_LATENT_SIGNAL_SLOTS * 2;

/// Per-head slot counts for [`LatentIntrinsicStateV2`].
pub const V2_STRUCTURE_SLOT_COUNT: usize = 13;
pub const V2_FLOW_SLOT_COUNT: usize = 15;
pub const V2_NEAR_HORIZON_SLOT_COUNT: usize = 10;
pub const V2_CYCLE_SLOT_COUNT: usize = 10;
pub const V2_CROSS_SECTION_SLOT_COUNT: usize = 7;
pub const V2_REGIME_SLOT_COUNT: usize = 6;

const _: () = {
    assert!(
        V2_STRUCTURE_SLOT_COUNT
            + V2_FLOW_SLOT_COUNT
            + V2_NEAR_HORIZON_SLOT_COUNT
            + V2_CYCLE_SLOT_COUNT
            + V2_CROSS_SECTION_SLOT_COUNT
            + V2_REGIME_SLOT_COUNT
            == V2_LATENT_SIGNAL_SLOTS
    );
    assert!(V2_LATENT_SIGNAL_SLOTS * 2 == V2_FUSED_LATENT_DIM);
};

const MIN_QUARTERLY_PERIOD_DAYS: i64 = 84;
const MAX_QUARTERLY_PERIOD_DAYS: i64 = 98;

/// Content-derived SHA-256 digest of a [`LatentIntrinsicStateV2`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct LatentStateDigestV2([u8; 32]);

impl LatentStateDigestV2 {
    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; 32] {
        &self.0
    }
}

impl fmt::Display for LatentStateDigestV2 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0 {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

/// Extended corporate-structure, operating-capital float, gross-profit,
/// book-vs-tax, cycle-phase, sector-partitioned cross-section, and Verdad
/// Capital deleveraging signals for one firm at the panel cutoff.
///
/// # Cadence Semantics
/// * `gross_margin_change` and `ncav_to_assets_change` align with the base
///   near-horizon head's selected cadence (`Quarterly` when valid quarterly
///   durations exist, otherwise `Annual`) and its contiguous `(latest, prior)`
///   period pair.
/// * `prior_year_net_debt_paydown_to_assets` and `asset_growth_rate` are
///   always annual-cadence signals computed from the latest unambiguous
///   contiguous annual period pair.
///
/// # Optional-Zero Disclosure Policy
/// Core required inputs (such as revenue, cost of goods sold, operating
/// income, receivables, inventories, net fixed assets, short/long-term debt,
/// cash, common dividends, and net income) fail closed as `None` when absent.
/// Supplementary disclosures that many filings legitimately omit when zero
/// (`DeferredRevenue`, `LeaseLiabilities`, `UnderfundedPensionLiability`,
/// `EquityMethodInvestments`, `NonControllingInterest`,
/// `IntangibleAmortization`, `NetCommonEquityIssuance`, and
/// `PreferredDividendsPaid`) default to zero when absent, but mask the
/// dependent signal as `None` whenever present with an invalid unit, temporal
/// shape, or sign. Missing disclosures can still materially affect ratios when
/// an omitted item is economically non-zero.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CorporateV2HeadExtensions {
    // Structure extensions (slots 6..=12).
    net_tangible_operating_assets_to_assets: Option<Binary64Scalar>,
    is_customer_funded_float: Option<bool>,
    restricted_cash_share: Option<Binary64Scalar>,
    non_operating_asset_share: Option<Binary64Scalar>,
    structural_subordination_share: Option<Binary64Scalar>,
    lease_liabilities_to_total_capital: Option<Binary64Scalar>,
    preferred_arrears_to_capital: Option<Binary64Scalar>,

    // Flow extensions (slots 21..=27).
    gross_margin: Option<Binary64Scalar>,
    gross_profit_to_tangible_assets: Option<Binary64Scalar>,
    operating_leverage_ratio: Option<Binary64Scalar>,
    pre_tax_ronta: Option<Binary64Scalar>,
    sbc_to_revenue: Option<Binary64Scalar>,
    current_tax_share_of_total_tax: Option<Binary64Scalar>,
    ebitda_less_capex_to_gross_debt: Option<Binary64Scalar>,

    // Near-horizon extensions (slots 34..=37).
    gross_margin_change: Option<Binary64Scalar>,
    prior_year_net_debt_paydown_to_assets: Option<Binary64Scalar>,
    asset_growth_rate: Option<Binary64Scalar>,
    ncav_to_assets_change: Option<Binary64Scalar>,

    // Cycle extensions (slots 42..=47).
    operating_margin_vs_cycle_median: Option<Binary64Scalar>,
    rotc_vs_cycle_median: Option<Binary64Scalar>,
    gross_margin_mad: Option<Binary64Scalar>,
    consecutive_deleveraging_years: Option<usize>,
    consecutive_sub_1x_interest_years: Option<usize>,
    cumulative_payout_ratio: Option<Binary64Scalar>,

    // Sector-partitioned cross-section ranks (slots 49..=54).
    sector_peer_count: usize,
    operating_margin_rank: Option<Binary64Scalar>,
    return_on_total_capital_rank: Option<Binary64Scalar>,
    current_ratio_rank: Option<Binary64Scalar>,
    debt_to_capital_rank: Option<Binary64Scalar>,
    gross_profit_to_tangible_assets_rank: Option<Binary64Scalar>,
    net_debt_paydown_rank: Option<Binary64Scalar>,

    // Regime extensions (slots 56..=60).
    v2_canonical_metric_coverage: Binary64Scalar,
    v2_mean_vendor_capture_age_days: Option<Binary64Scalar>,
    has_lifo_reserve: Option<bool>,
    has_capitalized_leases: Option<bool>,
}

impl CorporateV2HeadExtensions {
    #[must_use]
    pub const fn net_tangible_operating_assets_to_assets(&self) -> Option<Binary64Scalar> {
        self.net_tangible_operating_assets_to_assets
    }

    #[must_use]
    pub const fn is_customer_funded_float(&self) -> Option<bool> {
        self.is_customer_funded_float
    }

    #[must_use]
    pub const fn restricted_cash_share(&self) -> Option<Binary64Scalar> {
        self.restricted_cash_share
    }

    #[must_use]
    pub const fn non_operating_asset_share(&self) -> Option<Binary64Scalar> {
        self.non_operating_asset_share
    }

    #[must_use]
    pub const fn structural_subordination_share(&self) -> Option<Binary64Scalar> {
        self.structural_subordination_share
    }

    #[must_use]
    pub const fn lease_liabilities_to_total_capital(&self) -> Option<Binary64Scalar> {
        self.lease_liabilities_to_total_capital
    }

    #[must_use]
    pub const fn preferred_arrears_to_capital(&self) -> Option<Binary64Scalar> {
        self.preferred_arrears_to_capital
    }

    #[must_use]
    pub const fn gross_margin(&self) -> Option<Binary64Scalar> {
        self.gross_margin
    }

    #[must_use]
    pub const fn gross_profit_to_tangible_assets(&self) -> Option<Binary64Scalar> {
        self.gross_profit_to_tangible_assets
    }

    #[must_use]
    pub const fn operating_leverage_ratio(&self) -> Option<Binary64Scalar> {
        self.operating_leverage_ratio
    }

    #[must_use]
    pub const fn pre_tax_ronta(&self) -> Option<Binary64Scalar> {
        self.pre_tax_ronta
    }

    #[must_use]
    pub const fn sbc_to_revenue(&self) -> Option<Binary64Scalar> {
        self.sbc_to_revenue
    }

    #[must_use]
    pub const fn current_tax_share_of_total_tax(&self) -> Option<Binary64Scalar> {
        self.current_tax_share_of_total_tax
    }

    #[must_use]
    pub const fn ebitda_less_capex_to_gross_debt(&self) -> Option<Binary64Scalar> {
        self.ebitda_less_capex_to_gross_debt
    }

    #[must_use]
    pub const fn gross_margin_change(&self) -> Option<Binary64Scalar> {
        self.gross_margin_change
    }

    #[must_use]
    pub const fn prior_year_net_debt_paydown_to_assets(&self) -> Option<Binary64Scalar> {
        self.prior_year_net_debt_paydown_to_assets
    }

    #[must_use]
    pub const fn asset_growth_rate(&self) -> Option<Binary64Scalar> {
        self.asset_growth_rate
    }

    #[must_use]
    pub const fn ncav_to_assets_change(&self) -> Option<Binary64Scalar> {
        self.ncav_to_assets_change
    }

    #[must_use]
    pub const fn operating_margin_vs_cycle_median(&self) -> Option<Binary64Scalar> {
        self.operating_margin_vs_cycle_median
    }

    #[must_use]
    pub const fn rotc_vs_cycle_median(&self) -> Option<Binary64Scalar> {
        self.rotc_vs_cycle_median
    }

    #[must_use]
    pub const fn gross_margin_mad(&self) -> Option<Binary64Scalar> {
        self.gross_margin_mad
    }

    #[must_use]
    pub const fn consecutive_deleveraging_years(&self) -> Option<usize> {
        self.consecutive_deleveraging_years
    }

    #[must_use]
    pub const fn consecutive_sub_1x_interest_years(&self) -> Option<usize> {
        self.consecutive_sub_1x_interest_years
    }

    #[must_use]
    pub const fn cumulative_payout_ratio(&self) -> Option<Binary64Scalar> {
        self.cumulative_payout_ratio
    }

    #[must_use]
    pub const fn sector_peer_count(&self) -> usize {
        self.sector_peer_count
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

    #[must_use]
    pub const fn gross_profit_to_tangible_assets_rank(&self) -> Option<Binary64Scalar> {
        self.gross_profit_to_tangible_assets_rank
    }

    #[must_use]
    pub const fn net_debt_paydown_rank(&self) -> Option<Binary64Scalar> {
        self.net_debt_paydown_rank
    }

    #[must_use]
    pub const fn v2_canonical_metric_coverage(&self) -> Binary64Scalar {
        self.v2_canonical_metric_coverage
    }

    #[must_use]
    pub const fn v2_mean_vendor_capture_age_days(&self) -> Option<Binary64Scalar> {
        self.v2_mean_vendor_capture_age_days
    }

    #[must_use]
    pub const fn has_lifo_reserve(&self) -> Option<bool> {
        self.has_lifo_reserve
    }

    #[must_use]
    pub const fn has_capitalized_leases(&self) -> Option<bool> {
        self.has_capitalized_leases
    }
}

/// Complete v2 firm snapshot combining the v1 six-head snapshot with
/// [`CorporateV2HeadExtensions`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SixHeadFirmSnapshotV2 {
    base: SixHeadFirmSnapshot,
    extensions: CorporateV2HeadExtensions,
}

impl SixHeadFirmSnapshotV2 {
    #[must_use]
    pub const fn base(&self) -> &SixHeadFirmSnapshot {
        &self.base
    }

    #[must_use]
    pub const fn extensions(&self) -> &CorporateV2HeadExtensions {
        &self.extensions
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        self.base.firm()
    }
}

/// Deterministic, cutoff-anchored v2 latent intrinsic-value state carrying all
/// 61 Graham and Dodd, Geoff Gannon, and Verdad Capital signal slots paired
/// with explicit observation presence masks.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LatentIntrinsicStateV2 {
    firm: FirmId,
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    slots: [LatentFeatureSlot; V2_LATENT_SIGNAL_SLOTS],
    fused: [Binary64Scalar; V2_FUSED_LATENT_DIM],
    digest: LatentStateDigestV2,
}

impl LatentIntrinsicStateV2 {
    #[must_use]
    pub fn from_snapshot(snapshot: &SixHeadFirmSnapshotV2) -> Self {
        let base = &snapshot.base;
        let ext = &snapshot.extensions;
        let slots = build_v2_slots(base, ext);

        let mut fused = [Binary64Scalar::ZERO; V2_FUSED_LATENT_DIM];
        for (idx, slot) in slots.iter().enumerate() {
            fused[2 * idx] = slot.value();
            fused[2 * idx + 1] = if slot.is_observed() {
                Binary64Scalar::ONE
            } else {
                Binary64Scalar::ZERO
            };
        }

        let digest = compute_v2_digest(
            base.firm(),
            base.cutoff(),
            base.profile_id(),
            base.currency(),
            &fused,
        );

        Self {
            firm: base.firm().clone(),
            cutoff: base.cutoff(),
            profile_id: base.profile_id(),
            currency: base.currency(),
            slots,
            fused,
            digest,
        }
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
    pub const fn profile_id(&self) -> NormalizationProfileId {
        self.profile_id
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn slots(&self) -> &[LatentFeatureSlot; V2_LATENT_SIGNAL_SLOTS] {
        &self.slots
    }

    #[must_use]
    pub const fn fused_vector(&self) -> &[Binary64Scalar; V2_FUSED_LATENT_DIM] {
        &self.fused
    }

    #[must_use]
    pub const fn digest(&self) -> LatentStateDigestV2 {
        self.digest
    }

    #[must_use]
    pub fn observed_slot_count(&self) -> usize {
        self.slots.iter().filter(|s| s.is_observed()).count()
    }
}

/// Complete v2 panel encoding aligned in canonical firm order.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SixHeadPanelEncodingV2 {
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    snapshots: Box<[SixHeadFirmSnapshotV2]>,
    latent_states: Box<[LatentIntrinsicStateV2]>,
}

impl SixHeadPanelEncodingV2 {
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
    pub fn snapshots(&self) -> &[SixHeadFirmSnapshotV2] {
        &self.snapshots
    }

    #[must_use]
    pub fn latent_states(&self) -> &[LatentIntrinsicStateV2] {
        &self.latent_states
    }
}

/// Deterministic v2 six-head encoder covering v1 + v2 canonical metrics
/// (Graham and Dodd, Geoff Gannon, and Verdad Capital corporate-structure,
/// float, cycle-phase, and deleveraging signals).
pub struct SixHeadEncoderV2;

impl SixHeadEncoderV2 {
    /// Extract a deterministic v2 panel encoding without perturbing v1
    /// [`crate::LatentIntrinsicState`] or v1 checkpoints.
    #[must_use]
    pub fn encode(
        panel: &FeaturePanel<'_>,
        metadata: &CrossSectionMetadata,
    ) -> SixHeadPanelEncodingV2 {
        let base_enc = SixHeadEncoder::encode(panel, metadata);
        let cutoff = base_enc.cutoff();
        let by_firm = collect_v2_series(panel);

        let empty_series = V2FirmSeries::new();
        let mut raw_extensions: Vec<CorporateV2HeadExtensions> = base_enc
            .snapshots()
            .iter()
            .map(|snap| {
                let series = by_firm.get(snap.firm()).unwrap_or(&empty_series);
                extract_v2_extensions(snap, series, metadata, cutoff)
            })
            .collect();

        assign_v2_cross_section_ranks(base_enc.snapshots(), &mut raw_extensions, metadata, cutoff);

        let mut snapshots = Vec::with_capacity(base_enc.snapshots().len());
        let mut latent_states = Vec::with_capacity(base_enc.snapshots().len());
        for (base, extensions) in base_enc.snapshots().iter().cloned().zip(raw_extensions) {
            let snap_v2 = SixHeadFirmSnapshotV2 { base, extensions };
            let latent_v2 = LatentIntrinsicStateV2::from_snapshot(&snap_v2);
            snapshots.push(snap_v2);
            latent_states.push(latent_v2);
        }

        SixHeadPanelEncodingV2 {
            cutoff,
            profile_id: base_enc.profile_id(),
            currency: base_enc.currency(),
            snapshots: snapshots.into_boxed_slice(),
            latent_states: latent_states.into_boxed_slice(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct EndOrderedPeriod {
    end: CivilDate,
    start: CivilDate,
}

impl EndOrderedPeriod {
    const fn from_period(period: EconomicPeriod) -> Self {
        Self {
            end: period.end(),
            start: period.start(),
        }
    }

    fn period(self) -> EconomicPeriod {
        EconomicPeriod::new(self.start, self.end).expect("validated period")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum V2Value {
    Valid(Money),
    Invalid,
}

type V2MetricMap = BTreeMap<CanonicalFundamentalMetric, V2Value>;

fn has_valid(map: &V2MetricMap) -> bool {
    map.values().any(|v| matches!(v, V2Value::Valid(_)))
}

fn valid_money(map: &V2MetricMap, metric: CanonicalFundamentalMetric) -> Option<Money> {
    match map.get(&metric).copied() {
        Some(V2Value::Valid(money)) => Some(money),
        _ => None,
    }
}

/// Returns `Some(0)` ONLY when `metric` is absent, `Some(val)` when valid and
/// non-negative, and `None` when the metric was reported invalidly (preventing
/// invalid negative/wrong-unit values from silently aliasing zero).
fn opt_nn_or_zero(map: &V2MetricMap, metric: CanonicalFundamentalMetric) -> Option<Decimal> {
    match map.get(&metric).copied() {
        None => Some(Decimal::ZERO),
        Some(V2Value::Valid(money)) => NonNegativeMoney::try_from(money)
            .ok()
            .map(NonNegativeMoney::amount),
        Some(V2Value::Invalid) => None,
    }
}

fn opt_signed_or_zero(map: &V2MetricMap, metric: CanonicalFundamentalMetric) -> Option<Decimal> {
    match map.get(&metric).copied() {
        None => Some(Decimal::ZERO),
        Some(V2Value::Valid(money)) => Some(money.amount()),
        Some(V2Value::Invalid) => None,
    }
}

/// Distinguishes absent (`Ok(None)`) from valid non-negative (`Ok(Some(v))`)
/// and present-but-invalid (`Err(())`) so reconciliation can detect missing
/// aggregates without letting invalid observations masquerade as absent.
fn opt_nn_present(
    map: &V2MetricMap,
    metric: CanonicalFundamentalMetric,
) -> Result<Option<NonNegativeMoney>, ()> {
    match map.get(&metric).copied() {
        None => Ok(None),
        Some(V2Value::Valid(money)) => NonNegativeMoney::try_from(money).map(Some).map_err(|_| ()),
        Some(V2Value::Invalid) => Err(()),
    }
}

struct SelectedV2Durations<'a> {
    latest: (EconomicPeriod, &'a V2MetricMap),
    prior: Option<(EconomicPeriod, &'a V2MetricMap)>,
}

/// Selects the unambiguous latest valid duration ordered by end date, and
/// optionally the latest strictly non-overlapping valid predecessor. Ignores
/// invalid-only maps before counting candidates and returns `None` if two
/// distinct valid durations share the maximum end date.
fn select_latest_and_prior_v2(
    durations: &BTreeMap<EndOrderedPeriod, V2MetricMap>,
) -> Option<SelectedV2Durations<'_>> {
    let mut rev = durations.iter().rev().filter(|(_, map)| has_valid(map));
    let (&latest_key, latest_map) = rev.next()?;
    let mut prior: Option<(EconomicPeriod, &V2MetricMap)> = None;
    for (&cand_key, cand_map) in rev {
        if cand_key.end == latest_key.end {
            return None;
        }
        if cand_key.end < latest_key.start {
            let ambiguous_prior = durations
                .iter()
                .filter(|(k, map)| k.end == cand_key.end && has_valid(map))
                .count()
                > 1;
            if !ambiguous_prior {
                prior = Some((cand_key.period(), cand_map));
            }
            break;
        }
    }
    Some(SelectedV2Durations {
        latest: (latest_key.period(), latest_map),
        prior,
    })
}

struct V2FirmSeries<'panel> {
    annual_instants: BTreeMap<CivilDate, V2MetricMap>,
    quarterly_instants: BTreeMap<CivilDate, V2MetricMap>,
    annual_durations: BTreeMap<EndOrderedPeriod, V2MetricMap>,
    quarterly_durations: BTreeMap<EndOrderedPeriod, V2MetricMap>,
    observations: Vec<&'panel NormalizedObservation>,
    valid_canonical_seen: BTreeSet<CanonicalFundamentalMetric>,
}

impl V2FirmSeries<'_> {
    fn new() -> Self {
        Self {
            annual_instants: BTreeMap::new(),
            quarterly_instants: BTreeMap::new(),
            annual_durations: BTreeMap::new(),
            quarterly_durations: BTreeMap::new(),
            observations: Vec::new(),
            valid_canonical_seen: BTreeSet::new(),
        }
    }

    fn instant_at(&self, date: CivilDate, cadence: VendorPeriodicity) -> Option<&V2MetricMap> {
        match cadence {
            VendorPeriodicity::Annual => self.annual_instants.get(&date).filter(|m| has_valid(m)),
            VendorPeriodicity::Quarterly => self
                .quarterly_instants
                .get(&date)
                .filter(|m| has_valid(m))
                .or_else(|| self.annual_instants.get(&date).filter(|m| has_valid(m))),
        }
    }

    fn latest_instant(&self) -> Option<(CivilDate, &V2MetricMap)> {
        let a = self
            .annual_instants
            .iter()
            .rev()
            .find(|(_, m)| has_valid(m));
        let q = self
            .quarterly_instants
            .iter()
            .rev()
            .find(|(_, m)| has_valid(m));
        match (a, q) {
            (Some((&ad, _am)), Some((&qd, qm))) if qd > ad => Some((qd, qm)),
            (Some((&ad, am)), _) => Some((ad, am)),
            (None, Some((&qd, qm))) => Some((qd, qm)),
            (None, None) => None,
        }
    }

    fn duration_map(
        &self,
        period: EconomicPeriod,
        cadence: VendorPeriodicity,
    ) -> Option<&V2MetricMap> {
        let key = EndOrderedPeriod::from_period(period);
        let map = match cadence {
            VendorPeriodicity::Annual => self.annual_durations.get(&key),
            VendorPeriodicity::Quarterly => self.quarterly_durations.get(&key),
        };
        map.filter(|m| has_valid(m))
    }

    /// Collects unambiguous, strictly non-overlapping valid annual durations
    /// capped to the trailing [`MAX_CYCLE_YEARS`] periods, matching the base
    /// cycle head's observation window and overlap exclusion rules.
    fn cycle_annual_durations(&self) -> Vec<(EconomicPeriod, &V2MetricMap)> {
        let mut counts: BTreeMap<CivilDate, usize> = BTreeMap::new();
        for (key, map) in &self.annual_durations {
            if has_valid(map) {
                *counts.entry(key.end).or_insert(0) += 1;
            }
        }
        let candidates: Vec<(EconomicPeriod, &V2MetricMap)> = self
            .annual_durations
            .iter()
            .filter(|(k, m)| has_valid(m) && counts.get(&k.end) == Some(&1))
            .map(|(k, m)| (k.period(), m))
            .collect();

        let len = candidates.len();
        let mut overlaps = vec![false; len];
        for idx in 1..len {
            if candidates[idx].0.start() <= candidates[idx - 1].0.end() {
                overlaps[idx] = true;
            }
        }
        let mut min_next_start: Option<CivilDate> = None;
        for idx in (0..len).rev() {
            if min_next_start.is_some_and(|next_start| next_start <= candidates[idx].0.end()) {
                overlaps[idx] = true;
            }
            let start = candidates[idx].0.start();
            min_next_start = Some(min_next_start.map_or(start, |prev_min| prev_min.min(start)));
        }

        let mut selected: Vec<(EconomicPeriod, &V2MetricMap)> = candidates
            .into_iter()
            .zip(overlaps)
            .filter_map(|(candidate, is_overlapping)| (!is_overlapping).then_some(candidate))
            .collect();
        if selected.len() > MAX_CYCLE_YEARS {
            let drop_prefix = selected.len() - MAX_CYCLE_YEARS;
            selected.drain(..drop_prefix);
        }
        selected
    }
    fn latest_valid_annual_end(&self) -> Option<CivilDate> {
        self.annual_durations
            .iter()
            .rev()
            .find(|(_, m)| has_valid(m))
            .map(|(k, _)| k.end)
    }
}

fn insert_v2_value(map: &mut V2MetricMap, metric: CanonicalFundamentalMetric, value: V2Value) {
    map.entry(metric)
        .and_modify(|existing| {
            if matches!(value, V2Value::Invalid) {
                *existing = V2Value::Invalid;
            }
        })
        .or_insert(value);
}

type InvalidDurationIndex = BTreeMap<
    FirmId,
    BTreeMap<(VendorPeriodicity, CivilDate), BTreeSet<CanonicalFundamentalMetric>>,
>;

fn record_v2_observation(
    series: &mut V2FirmSeries<'_>,
    invalid_duration_by_end: &mut InvalidDurationIndex,
    firm: &FirmId,
    econ_time: EconomicTime,
    canonical: CanonicalFundamentalMetric,
    cadence: VendorPeriodicity,
    value: V2Value,
) {
    match (econ_time, canonical.temporal_shape(), cadence) {
        (
            EconomicTime::Instant { date },
            MetricTemporalShape::Instant,
            VendorPeriodicity::Annual,
        ) => {
            insert_v2_value(
                series.annual_instants.entry(date).or_default(),
                canonical,
                value,
            );
        }
        (
            EconomicTime::Instant { date },
            MetricTemporalShape::Instant,
            VendorPeriodicity::Quarterly,
        ) => {
            insert_v2_value(
                series.quarterly_instants.entry(date).or_default(),
                canonical,
                value,
            );
        }
        (
            EconomicTime::Duration { period },
            MetricTemporalShape::Duration,
            VendorPeriodicity::Annual,
        ) if is_annual(period) => {
            insert_v2_value(
                series
                    .annual_durations
                    .entry(EndOrderedPeriod::from_period(period))
                    .or_default(),
                canonical,
                value,
            );
        }
        (
            EconomicTime::Duration { period },
            MetricTemporalShape::Duration,
            VendorPeriodicity::Quarterly,
        ) if is_quarterly(period) => {
            insert_v2_value(
                series
                    .quarterly_durations
                    .entry(EndOrderedPeriod::from_period(period))
                    .or_default(),
                canonical,
                value,
            );
        }
        // Retain wrong-shape observations against their expected canonical
        // temporal shape so optional-zero disclosures mask as Invalid instead
        // of appearing absent and defaulting to zero.
        (
            EconomicTime::Duration { period },
            MetricTemporalShape::Instant,
            VendorPeriodicity::Annual,
        ) => {
            insert_v2_value(
                series.annual_instants.entry(period.end()).or_default(),
                canonical,
                V2Value::Invalid,
            );
        }
        (
            EconomicTime::Duration { period },
            MetricTemporalShape::Instant,
            VendorPeriodicity::Quarterly,
        ) => {
            insert_v2_value(
                series.quarterly_instants.entry(period.end()).or_default(),
                canonical,
                V2Value::Invalid,
            );
        }
        (EconomicTime::Instant { date }, MetricTemporalShape::Duration, cadence) => {
            invalid_duration_by_end
                .entry(firm.clone())
                .or_default()
                .entry((cadence, date))
                .or_default()
                .insert(canonical);
        }
        (EconomicTime::Duration { .. }, MetricTemporalShape::Duration, _) => {}
    }
}

fn collect_v2_series<'panel>(
    panel: &FeaturePanel<'panel>,
) -> BTreeMap<FirmId, V2FirmSeries<'panel>> {
    let mut by_firm: BTreeMap<FirmId, V2FirmSeries<'panel>> = BTreeMap::new();
    let mut invalid_duration_by_end = InvalidDurationIndex::new();
    for (_, firm) in panel.firms() {
        by_firm.insert(firm.clone(), V2FirmSeries::new());
    }
    for cell in panel.cells() {
        let obs = cell.observation();
        let coord = obs.coordinate();
        let Some(series) = by_firm.get_mut(coord.firm()) else {
            continue;
        };
        series.observations.push(obs);
        let Some(canonical) = CanonicalFundamentalMetric::from_analytical_metric_id(coord.metric())
        else {
            continue;
        };
        let value = if is_valid_canonical_observation(obs, canonical) {
            series.valid_canonical_seen.insert(canonical);
            V2Value::Valid(obs.value())
        } else {
            V2Value::Invalid
        };
        let Some(cadence) = resolve_period_cadence(obs) else {
            continue;
        };
        record_v2_observation(
            series,
            &mut invalid_duration_by_end,
            coord.firm(),
            coord.economic_time(),
            canonical,
            cadence,
            value,
        );
    }
    // Propagate wrong-shape duration invalidations in O(D log I) per firm
    // rather than scanning the duration map once per invalid date.
    for (firm, by_cadence_date) in invalid_duration_by_end {
        let Some(series) = by_firm.get_mut(&firm) else {
            continue;
        };
        for (cadence, durations) in [
            (VendorPeriodicity::Annual, &mut series.annual_durations),
            (
                VendorPeriodicity::Quarterly,
                &mut series.quarterly_durations,
            ),
        ] {
            for (key, map) in durations.iter_mut() {
                if let Some(metrics) = by_cadence_date.get(&(cadence, key.end)) {
                    for &metric in metrics {
                        insert_v2_value(map, metric, V2Value::Invalid);
                    }
                }
            }
        }
    }
    by_firm
}

fn is_annual(period: EconomicPeriod) -> bool {
    let days = period.end().days_since(period.start()) + 1;
    (MIN_ANNUAL_PERIOD_DAYS..=MAX_ANNUAL_PERIOD_DAYS).contains(&days)
}

fn is_quarterly(period: EconomicPeriod) -> bool {
    let days = period.end().days_since(period.start()) + 1;
    (MIN_QUARTERLY_PERIOD_DAYS..=MAX_QUARTERLY_PERIOD_DAYS).contains(&days)
}

fn nn(map: &V2MetricMap, metric: CanonicalFundamentalMetric) -> Option<NonNegativeMoney> {
    valid_money(map, metric).and_then(|m| NonNegativeMoney::try_from(m).ok())
}

fn sw(d: Decimal) -> SignedWide {
    SignedWide::from_scaled_decimal(d)
}

fn sum_w(vals: &[Decimal]) -> SignedWide {
    vals.iter()
        .fold(SignedWide::from_usize(0), |acc, &d| acc.add(&sw(d)))
}

fn total_assets_wide(stocks: &V2MetricMap) -> Option<SignedWide> {
    use CanonicalFundamentalMetric as M;
    Some(sum_w(&[
        nn(stocks, M::CashAssets)?.amount(),
        nn(stocks, M::Receivables)?.amount(),
        nn(stocks, M::Inventories)?.amount(),
        nn(stocks, M::OtherCurrentAssets)?.amount(),
        nn(stocks, M::NetFixedAssets)?.amount(),
        nn(stocks, M::IntangibleAssets)?.amount(),
    ]))
}

fn total_tangible_assets_wide(stocks: &V2MetricMap) -> Option<SignedWide> {
    use CanonicalFundamentalMetric as M;
    Some(sum_w(&[
        nn(stocks, M::CashAssets)?.amount(),
        nn(stocks, M::Receivables)?.amount(),
        nn(stocks, M::Inventories)?.amount(),
        nn(stocks, M::OtherCurrentAssets)?.amount(),
        nn(stocks, M::NetFixedAssets)?.amount(),
    ]))
}

fn total_capital_wide(stocks: &V2MetricMap) -> Option<SignedWide> {
    use CanonicalFundamentalMetric as M;
    let total = sum_w(&[
        nn(stocks, M::ShortTermDebt)?.amount(),
        nn(stocks, M::LongTermDebt)?.amount(),
        nn(stocks, M::PriorEquityClaims)?.amount(),
        valid_money(stocks, M::CommonBookEquity)?.amount(),
    ]);
    (!total.is_negative()).then_some(total)
}

fn nta_wide(stocks: &V2MetricMap) -> Option<SignedWide> {
    use CanonicalFundamentalMetric as M;
    let pos = sum_w(&[
        nn(stocks, M::Receivables)?.amount(),
        nn(stocks, M::Inventories)?.amount(),
        nn(stocks, M::NetFixedAssets)?.amount(),
    ]);
    let neg = sum_w(&[
        nn(stocks, M::TradeAndAccruedCurrentLiabilities)?.amount(),
        opt_nn_or_zero(stocks, M::DeferredRevenue)?,
    ]);
    Some(pos.sub(&neg))
}

fn net_debt_wide(stocks: &V2MetricMap) -> Option<SignedWide> {
    use CanonicalFundamentalMetric as M;
    let debt = sum_w(&[
        nn(stocks, M::ShortTermDebt)?.amount(),
        nn(stocks, M::LongTermDebt)?.amount(),
        opt_nn_or_zero(stocks, M::LeaseLiabilities)?,
        opt_nn_or_zero(stocks, M::UnderfundedPensionLiability)?,
    ]);
    let cash = sw(nn(stocks, M::CashAssets)?.amount());
    Some(debt.sub(&cash))
}

fn ncav_wide(stocks: &V2MetricMap) -> Option<SignedWide> {
    use CanonicalFundamentalMetric as M;
    let ca = sum_w(&[
        nn(stocks, M::CashAssets)?.amount(),
        nn(stocks, M::Receivables)?.amount(),
        nn(stocks, M::Inventories)?.amount(),
        nn(stocks, M::OtherCurrentAssets)?.amount(),
    ]);
    let claims = sum_w(&[
        nn(stocks, M::TradeAndAccruedCurrentLiabilities)?.amount(),
        nn(stocks, M::ShortTermDebt)?.amount(),
        nn(stocks, M::LongTermDebt)?.amount(),
        nn(stocks, M::OtherNonCurrentLiabilities)?.amount(),
        nn(stocks, M::PriorEquityClaims)?.amount(),
    ]);
    Some(ca.sub(&claims))
}

fn gross_profit_wide(flows: &V2MetricMap) -> Option<SignedWide> {
    use CanonicalFundamentalMetric as M;
    let rev = nn(flows, M::Revenue)?;
    let cogs = nn(flows, M::CostOfGoodsSold)?;
    Some(sw(rev.amount()).sub(&sw(cogs.amount())))
}

fn operating_income_wide(flows: &V2MetricMap) -> Option<SignedWide> {
    use CanonicalFundamentalMetric as M;
    match flows.get(&M::OperatingIncome).copied() {
        Some(V2Value::Valid(ebit)) => return Some(sw(ebit.amount())),
        Some(V2Value::Invalid) => return None,
        None => {}
    }
    let rev = nn(flows, M::Revenue)?;
    let opex = nn(flows, M::CashOperatingExpenses)?;
    let dep = nn(flows, M::DepreciationAndAmortizationPpe)?;
    let amort = opt_nn_or_zero(flows, M::IntangibleAmortization)?;
    Some(
        sw(rev.amount())
            .sub(&sw(opex.amount()))
            .sub(&sw(dep.amount()))
            .sub(&sw(amort)),
    )
}

fn extract_v2_extensions(
    base: &SixHeadFirmSnapshot,
    series: &V2FirmSeries<'_>,
    metadata: &CrossSectionMetadata,
    cutoff: KnowledgeTime,
) -> CorporateV2HeadExtensions {
    let firm = base.firm();
    let (bs_date, bs_stocks) = match series.latest_instant() {
        Some((d, s)) => (d, Some(s)),
        None => (cutoff.utc_date(), None),
    };
    let industrial_allowed = metadata.permits_industrial_floors(firm, bs_date, cutoff);
    let structure = extract_v2_structure(bs_stocks, industrial_allowed);

    let latest_annual_sel = select_latest_and_prior_v2(&series.annual_durations);
    let latest_annual = latest_annual_sel.as_ref().map(|sel| sel.latest);
    let latest_valid_annual_end = series.latest_valid_annual_end();
    let cycle_annuals = series.cycle_annual_durations();
    let latest_annual_is_current = latest_annual_sel.is_some()
        && latest_valid_annual_end.is_some()
        && cycle_annuals.last().map(|(p, _)| p.end()) == latest_valid_annual_end;
    let flow = extract_v2_flow(latest_annual, series, firm, metadata, cutoff);
    let near = extract_v2_near_horizon(
        base,
        latest_annual_sel.as_ref(),
        series,
        firm,
        metadata,
        cutoff,
    );
    let cycle = extract_v2_cycle(&cycle_annuals, series, latest_annual_is_current);
    let regime = extract_v2_regime(series, bs_stocks);

    CorporateV2HeadExtensions {
        net_tangible_operating_assets_to_assets: structure.0,
        is_customer_funded_float: structure.1,
        restricted_cash_share: structure.2,
        non_operating_asset_share: structure.3,
        structural_subordination_share: structure.4,
        lease_liabilities_to_total_capital: structure.5,
        preferred_arrears_to_capital: structure.6,
        gross_margin: flow.0,
        gross_profit_to_tangible_assets: flow.1,
        operating_leverage_ratio: flow.2,
        pre_tax_ronta: flow.3,
        sbc_to_revenue: flow.4,
        current_tax_share_of_total_tax: flow.5,
        ebitda_less_capex_to_gross_debt: flow.6,
        gross_margin_change: near.0,
        prior_year_net_debt_paydown_to_assets: near.1,
        asset_growth_rate: near.2,
        ncav_to_assets_change: near.3,
        operating_margin_vs_cycle_median: cycle.0,
        rotc_vs_cycle_median: cycle.1,
        gross_margin_mad: cycle.2,
        consecutive_deleveraging_years: cycle.3,
        consecutive_sub_1x_interest_years: cycle.4,
        cumulative_payout_ratio: cycle.5,
        sector_peer_count: 0,
        operating_margin_rank: None,
        return_on_total_capital_rank: None,
        current_ratio_rank: None,
        debt_to_capital_rank: None,
        gross_profit_to_tangible_assets_rank: None,
        net_debt_paydown_rank: None,
        v2_canonical_metric_coverage: regime.0,
        v2_mean_vendor_capture_age_days: regime.1,
        has_lifo_reserve: regime.2,
        has_capitalized_leases: regime.3,
    }
}

type StructureExtTuple = (
    Option<Binary64Scalar>,
    Option<bool>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
);

fn extract_v2_structure(
    bs_stocks: Option<&V2MetricMap>,
    industrial_allowed: bool,
) -> StructureExtTuple {
    use CanonicalFundamentalMetric as M;
    let Some(stocks) = bs_stocks else {
        return (None, None, None, None, None, None, None);
    };
    let assets = total_assets_wide(stocks);
    let capital = total_capital_wide(stocks);

    let (nta_to_assets, is_float) = if industrial_allowed {
        let nta = nta_wide(stocks);
        let ratio = match (nta, assets) {
            (Some(n), Some(a)) if a.is_positive() => signed_wide_ratio_to_binary64(n, a),
            _ => None,
        };
        let float_flag = nta.map(|n| !n.is_positive());
        (ratio, float_flag)
    } else {
        (None, None)
    };

    let restricted_share = match (nn(stocks, M::CashAssets), nn(stocks, M::RestrictedCash)) {
        (Some(cash), Some(restr)) => {
            let denom = sum_w(&[cash.amount(), restr.amount()]);
            if denom.is_positive() {
                signed_wide_ratio_to_binary64(sw(restr.amount()), denom)
            } else {
                None
            }
        }
        _ => None,
    };

    let non_op_share = match (
        nn(stocks, M::CashAssets),
        nn(stocks, M::CrossShareholdingsAndInvestments),
        opt_nn_or_zero(stocks, M::EquityMethodInvestments),
        assets,
    ) {
        (Some(cash), Some(cross), Some(eq_meth), Some(a)) if a.is_positive() => {
            let idle = sum_w(&[cash.amount(), cross.amount(), eq_meth]);
            signed_wide_ratio_to_binary64(idle, a)
        }
        _ => None,
    };

    // PriorEquityClaims in scuro aggregates preferred equity and
    // NonControllingInterest; CumulativePreferredArrears is a separate senior
    // claim included in CorporateStructureLayer::total_prior_equity_claims().
    // Count each senior claim once and mask contradictory or invalid filings.
    let subordination_share = match (
        nn(stocks, M::SubsidiaryDebt),
        nn(stocks, M::ParentDebt),
        opt_nn_or_zero(stocks, M::NonControllingInterest),
        opt_nn_present(stocks, M::PriorEquityClaims),
        opt_nn_or_zero(stocks, M::CumulativePreferredArrears),
    ) {
        (Some(sub_d), Some(par_d), Some(nci), Ok(opt_prior), Some(arrears)) => {
            let total_prior = match opt_prior {
                Some(prior) if prior.amount() >= nci => Some(prior.amount()),
                Some(_) => None,
                None => Some(nci),
            };
            total_prior.and_then(|prior_eq| {
                let num = sum_w(&[sub_d.amount(), nci]);
                let den = sum_w(&[sub_d.amount(), par_d.amount(), prior_eq, arrears]);
                if den.is_positive() {
                    signed_wide_ratio_to_binary64(num, den)
                } else {
                    None
                }
            })
        }
        _ => None,
    };

    let lease_to_cap = match (nn(stocks, M::LeaseLiabilities), capital) {
        (Some(lease), Some(cap)) if cap.is_positive() => {
            signed_wide_ratio_to_binary64(sw(lease.amount()), cap)
        }
        _ => None,
    };
    let arrears_to_cap = match (nn(stocks, M::CumulativePreferredArrears), capital) {
        (Some(arr), Some(cap)) if cap.is_positive() => {
            signed_wide_ratio_to_binary64(sw(arr.amount()), cap)
        }
        _ => None,
    };

    (
        nta_to_assets,
        is_float,
        restricted_share,
        non_op_share,
        subordination_share,
        lease_to_cap,
        arrears_to_cap,
    )
}

type FlowExtTuple = (
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
);

fn extract_v2_flow(
    latest_annual: Option<(EconomicPeriod, &V2MetricMap)>,
    series: &V2FirmSeries<'_>,
    firm: &FirmId,
    metadata: &CrossSectionMetadata,
    cutoff: KnowledgeTime,
) -> FlowExtTuple {
    use CanonicalFundamentalMetric as M;
    let Some((period, flows)) = latest_annual else {
        return (None, None, None, None, None, None, None);
    };
    let stocks = series.instant_at(period.end(), VendorPeriodicity::Annual);
    let industrial_allowed = metadata.permits_industrial_floors(firm, period.end(), cutoff);
    let rev = nn(flows, M::Revenue);
    let gp = gross_profit_wide(flows);
    let ebit = operating_income_wide(flows);

    let gross_margin = match (gp, rev) {
        (Some(g), Some(r)) if r.amount() > Decimal::ZERO => {
            signed_wide_ratio_to_binary64(g, sw(r.amount()))
        }
        _ => None,
    };
    let gp_to_tangible = if industrial_allowed {
        match (gp, stocks.and_then(total_tangible_assets_wide)) {
            (Some(g), Some(ta)) if ta.is_positive() => signed_wide_ratio_to_binary64(g, ta),
            _ => None,
        }
    } else {
        None
    };
    let op_leverage = match (gp, ebit) {
        (Some(g), Some(e)) if e.is_positive() => signed_wide_ratio_to_binary64(g, e),
        _ => None,
    };
    let pre_tax_ronta = if industrial_allowed {
        match (ebit, stocks.and_then(nta_wide)) {
            (Some(e), Some(n)) if n.is_positive() => signed_wide_ratio_to_binary64(e, n),
            _ => None,
        }
    } else {
        None
    };
    let sbc_to_rev = match (nn(flows, M::StockBasedCompensation), rev) {
        (Some(sbc), Some(r)) if r.amount() > Decimal::ZERO => {
            signed_wide_ratio_to_binary64(sw(sbc.amount()), sw(r.amount()))
        }
        _ => None,
    };
    let current_tax_share = match (
        valid_money(flows, M::CurrentIncomeTaxExpense),
        valid_money(flows, M::IncomeTaxExpense),
    ) {
        (Some(curr), Some(tot)) if tot.amount() > Decimal::ZERO => {
            signed_wide_ratio_to_binary64(sw(curr.amount()), sw(tot.amount()))
        }
        _ => None,
    };
    let ebitda_less_capex_to_debt = match (
        ebit.as_ref(),
        nn(flows, M::DepreciationAndAmortizationPpe),
        opt_nn_or_zero(flows, M::IntangibleAmortization),
        nn(flows, M::CapitalExpenditures),
        stocks,
    ) {
        (Some(e), Some(dep), Some(amort), Some(capex), Some(st)) => {
            let ebitda_less_capex = e
                .add(&sw(dep.amount()))
                .add(&sw(amort))
                .sub(&sw(capex.amount()));
            let gross_debt = match (nn(st, M::ShortTermDebt), nn(st, M::LongTermDebt)) {
                (Some(s), Some(l)) => sum_w(&[s.amount(), l.amount()]),
                _ => SignedWide::from_usize(0),
            };
            if gross_debt.is_positive() {
                signed_wide_ratio_to_binary64(ebitda_less_capex, gross_debt)
            } else {
                None
            }
        }
        _ => None,
    };

    (
        gross_margin,
        gp_to_tangible,
        op_leverage,
        pre_tax_ronta,
        sbc_to_rev,
        current_tax_share,
        ebitda_less_capex_to_debt,
    )
}

type NearExtTuple = (
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
);

fn extract_v2_near_horizon(
    base: &SixHeadFirmSnapshot,
    latest_annual_sel: Option<&SelectedV2Durations<'_>>,
    series: &V2FirmSeries<'_>,
    firm: &FirmId,
    metadata: &CrossSectionMetadata,
    cutoff: KnowledgeTime,
) -> NearExtTuple {
    use CanonicalFundamentalMetric as M;
    // Align cadence-dependent near-horizon deltas (gross margin and NCAV) with
    // the exact cadence and contiguous period pair selected by the base
    // near-horizon head so slot 28 never disagrees with these signals.
    let (gm_change, ncav_change) = match (
        base.near_horizon().cadence(),
        base.near_horizon().latest_period(),
        base.near_horizon().prior_period(),
    ) {
        (Some(cadence), Some(curr_p), Some(prior_p)) => {
            let gm = match (
                series.duration_map(curr_p, cadence),
                series.duration_map(prior_p, cadence),
            ) {
                (Some(curr_f), Some(prior_f)) => match (
                    gross_profit_wide(curr_f),
                    nn(curr_f, M::Revenue),
                    gross_profit_wide(prior_f),
                    nn(prior_f, M::Revenue),
                ) {
                    (Some(cg), Some(cr), Some(pg), Some(pr))
                        if cr.amount() > Decimal::ZERO && pr.amount() > Decimal::ZERO =>
                    {
                        signed_wide_ratio_diff_to_binary64(cg, sw(cr.amount()), pg, sw(pr.amount()))
                    }
                    _ => None,
                },
                _ => None,
            };
            let industrial_both = metadata.permits_industrial_floors(firm, prior_p.end(), cutoff)
                && metadata.permits_industrial_floors(firm, curr_p.end(), cutoff);
            let ncav = if industrial_both {
                let curr_st = series.instant_at(curr_p.end(), cadence);
                let prior_st = series.instant_at(prior_p.end(), cadence);
                match (
                    curr_st.and_then(ncav_wide),
                    curr_st.and_then(total_assets_wide),
                    prior_st.and_then(ncav_wide),
                    prior_st.and_then(total_assets_wide),
                ) {
                    (Some(cn), Some(ca), Some(pn), Some(pa))
                        if ca.is_positive() && pa.is_positive() =>
                    {
                        signed_wide_ratio_diff_to_binary64(cn, ca, pn, pa)
                    }
                    _ => None,
                }
            } else {
                None
            };
            (gm, ncav)
        }
        _ => (None, None),
    };

    // Prior-year net-debt paydown and asset growth are explicitly annual signals
    // computed from the latest unambiguous contiguous annual pair.
    let (net_debt_paydown, asset_growth) = match latest_annual_sel {
        Some(SelectedV2Durations {
            latest: (curr_p, _),
            prior: Some((prior_p, _)),
        }) if prior_p.end().next_day() == Some(curr_p.start()) => {
            let prior_st = series.instant_at(prior_p.end(), VendorPeriodicity::Annual);
            let curr_st = series.instant_at(curr_p.end(), VendorPeriodicity::Annual);
            let prior_assets = prior_st.and_then(total_assets_wide);
            let curr_assets = curr_st.and_then(total_assets_wide);
            let paydown = match (
                prior_st.and_then(net_debt_wide),
                curr_st.and_then(net_debt_wide),
                prior_assets,
            ) {
                (Some(p_nd), Some(c_nd), Some(p_a)) if p_a.is_positive() => {
                    signed_wide_ratio_to_binary64(p_nd.sub(&c_nd), p_a)
                }
                _ => None,
            };
            let growth = match (curr_assets, prior_assets) {
                (Some(c_a), Some(p_a)) if p_a.is_positive() => {
                    signed_wide_ratio_to_binary64(c_a.sub(&p_a), p_a)
                }
                _ => None,
            };
            (paydown, growth)
        }
        _ => (None, None),
    };

    (gm_change, net_debt_paydown, asset_growth, ncav_change)
}

type CycleExtTuple = (
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<usize>,
    Option<usize>,
    Option<Binary64Scalar>,
);

#[derive(Clone, Debug)]
struct ExactRatio {
    num: BigInt,
    den: BigInt,
}

impl PartialEq for ExactRatio {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for ExactRatio {}

impl ExactRatio {
    fn new(num: BigInt, den: BigInt) -> Option<Self> {
        den.is_positive().then_some(Self { num, den })
    }

    fn sub(&self, other: &Self) -> Self {
        Self {
            num: &self.num * &other.den - &other.num * &self.den,
            den: &self.den * &other.den,
        }
    }

    fn midpoint(&self, other: &Self) -> Self {
        Self {
            num: &self.num * &other.den + &other.num * &self.den,
            den: (&self.den * &other.den) << 1_usize,
        }
    }

    fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    fn median(values: &[Self]) -> Option<Self> {
        if values.is_empty() {
            return None;
        }
        let mut sorted = values.to_vec();
        sorted.sort();
        let mid = sorted.len() / 2;
        if sorted.len() % 2 == 1 {
            Some(sorted.swap_remove(mid))
        } else {
            Some(sorted[mid - 1].midpoint(&sorted[mid]))
        }
    }

    /// Converts this exact rational (`den > 0`) to [`Binary64Scalar`] using a
    /// single nearest-even IEEE-754 rounding step.
    fn to_binary64(&self) -> Option<Binary64Scalar> {
        if self.num.is_zero() {
            return Some(Binary64Scalar::ZERO);
        }
        let neg = self.num.is_negative();
        let n = self.num.magnitude();
        let d = self.den.magnitude();

        let mut exp = i64::try_from(n.bits()).ok()? - i64::try_from(d.bits()).ok()?;
        let below = if exp >= 0 {
            let s = usize::try_from(exp).ok()?;
            n < &(d << s)
        } else {
            let s = usize::try_from(-exp).ok()?;
            &(n << s) < d
        };
        if below {
            exp -= 1;
        }

        if exp > 1023 {
            return None;
        }
        if exp < -1075 {
            return Some(Binary64Scalar::ZERO);
        }

        let shift = if exp >= -1022 { 52 - exp } else { 1074 };
        let (q_big, rem, d_eff): (BigUint, BigUint, BigUint) = if shift >= 0 {
            let s = usize::try_from(shift).ok()?;
            let scaled_n = n << s;
            (&scaled_n / d, &scaled_n % d, d.clone())
        } else {
            let s = usize::try_from(-shift).ok()?;
            let scaled_d = d << s;
            (n / &scaled_d, n % &scaled_d, scaled_d)
        };
        let mut q = u64::try_from(&q_big).ok()?;
        let twice_r = rem << 1_usize;
        if twice_r > d_eff || (twice_r == d_eff && (q & 1) == 1) {
            q += 1;
        }
        if q == 0 {
            return Some(Binary64Scalar::ZERO);
        }

        let sign_bit: u64 = if neg { 1_u64 << 63 } else { 0 };
        let bits = if exp >= -1022 {
            if q == (1_u64 << 53) {
                q >>= 1;
                exp += 1;
                if exp > 1023 {
                    return None;
                }
            }
            let biased_exp = u64::try_from(exp + 1023).ok()?;
            sign_bit | (biased_exp << 52) | (q & ((1_u64 << 52) - 1))
        } else if q == (1_u64 << 52) {
            sign_bit | (1_u64 << 52)
        } else {
            sign_bit | q
        };
        Binary64Scalar::try_new(f64::from_bits(bits))
    }
}

impl Ord for ExactRatio {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for ExactRatio {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn decimal_scaled_bigint(value: Decimal) -> BigInt {
    let mut scaled = BigInt::from(value.mantissa());
    let shift = 28_u32.saturating_sub(value.scale());
    if shift > 0 {
        scaled *= BigInt::from(10_u32).pow(shift);
    }
    scaled
}

fn operating_income_bigint(flows: &V2MetricMap) -> Option<BigInt> {
    use CanonicalFundamentalMetric as M;
    match flows.get(&M::OperatingIncome).copied() {
        Some(V2Value::Valid(ebit)) => return Some(decimal_scaled_bigint(ebit.amount())),
        Some(V2Value::Invalid) => return None,
        None => {}
    }
    let rev = nn(flows, M::Revenue)?;
    let opex = nn(flows, M::CashOperatingExpenses)?;
    let dep = nn(flows, M::DepreciationAndAmortizationPpe)?;
    let amort = opt_nn_or_zero(flows, M::IntangibleAmortization)?;
    Some(
        decimal_scaled_bigint(rev.amount())
            - decimal_scaled_bigint(opex.amount())
            - decimal_scaled_bigint(dep.amount())
            - decimal_scaled_bigint(amort),
    )
}

fn gross_profit_bigint(flows: &V2MetricMap) -> Option<BigInt> {
    use CanonicalFundamentalMetric as M;
    let rev = nn(flows, M::Revenue)?;
    let cogs = nn(flows, M::CostOfGoodsSold)?;
    Some(decimal_scaled_bigint(rev.amount()) - decimal_scaled_bigint(cogs.amount()))
}

fn total_capital_bigint(stocks: &V2MetricMap) -> Option<BigInt> {
    use CanonicalFundamentalMetric as M;
    let total = decimal_scaled_bigint(nn(stocks, M::ShortTermDebt)?.amount())
        + decimal_scaled_bigint(nn(stocks, M::LongTermDebt)?.amount())
        + decimal_scaled_bigint(nn(stocks, M::PriorEquityClaims)?.amount())
        + decimal_scaled_bigint(valid_money(stocks, M::CommonBookEquity)?.amount());
    total.is_positive().then_some(total)
}

struct CycleRatioSeries {
    op_margins: Vec<ExactRatio>,
    latest_margin: Option<ExactRatio>,
    rotcs: Vec<ExactRatio>,
    latest_rotc: Option<ExactRatio>,
    gross_margins: Vec<ExactRatio>,
}

fn extract_v2_cycle(
    annuals: &[(EconomicPeriod, &V2MetricMap)],
    series: &V2FirmSeries<'_>,
    latest_annual_is_current: bool,
) -> CycleExtTuple {
    let ratios = collect_cycle_ratio_series(annuals, series);
    let (deleverage_streak, zombie_streak, cumulative_payout) =
        collect_cycle_discipline(annuals, series);
    if latest_annual_is_current {
        (
            latest_minus_median_exact(&ratios.op_margins, ratios.latest_margin.as_ref()),
            latest_minus_median_exact(&ratios.rotcs, ratios.latest_rotc.as_ref()),
            median_absolute_deviation_exact(&ratios.gross_margins),
            deleverage_streak,
            zombie_streak,
            cumulative_payout,
        )
    } else {
        (
            None,
            None,
            median_absolute_deviation_exact(&ratios.gross_margins),
            None,
            None,
            cumulative_payout,
        )
    }
}

fn collect_cycle_ratio_series(
    annuals: &[(EconomicPeriod, &V2MetricMap)],
    series: &V2FirmSeries<'_>,
) -> CycleRatioSeries {
    use CanonicalFundamentalMetric as M;
    let mut op_margins = Vec::new();
    let mut rotcs = Vec::new();
    let mut gross_margins = Vec::new();
    let mut latest_margin = None;
    let mut latest_rotc = None;
    let last_idx = annuals.len().saturating_sub(1);

    for (idx, &(period, flows)) in annuals.iter().enumerate() {
        let st = series.instant_at(period.end(), VendorPeriodicity::Annual);
        if let (Some(ebit), Some(rev)) = (operating_income_bigint(flows), nn(flows, M::Revenue))
            && let Some(ratio) = ExactRatio::new(ebit, decimal_scaled_bigint(rev.amount()))
        {
            if idx == last_idx {
                latest_margin = Some(ratio.clone());
            }
            op_margins.push(ratio);
        }
        if let (Some(ebit), Some(cap)) = (
            operating_income_bigint(flows),
            st.and_then(total_capital_bigint),
        ) && let Some(ratio) = ExactRatio::new(ebit, cap)
        {
            if idx == last_idx {
                latest_rotc = Some(ratio.clone());
            }
            rotcs.push(ratio);
        }
        if let (Some(gp), Some(rev)) = (gross_profit_bigint(flows), nn(flows, M::Revenue))
            && let Some(ratio) = ExactRatio::new(gp, decimal_scaled_bigint(rev.amount()))
        {
            gross_margins.push(ratio);
        }
    }
    CycleRatioSeries {
        op_margins,
        latest_margin,
        rotcs,
        latest_rotc,
        gross_margins,
    }
}

fn collect_cycle_discipline(
    annuals: &[(EconomicPeriod, &V2MetricMap)],
    series: &V2FirmSeries<'_>,
) -> (Option<usize>, Option<usize>, Option<Binary64Scalar>) {
    use CanonicalFundamentalMetric as M;
    let mut deleverage_streak: Option<usize> = None;
    let mut zombie_streak: Option<usize> = None;
    let mut total_payout = SignedWide::from_usize(0);
    let mut total_common_earnings = SignedWide::from_usize(0);
    let mut payout_years = 0_usize;
    let mut payout_complete = true;

    for (idx, &(period, flows)) in annuals.iter().enumerate() {
        let contiguous = idx > 0 && annuals[idx - 1].0.end().next_day() == Some(period.start());
        let st = series.instant_at(period.end(), VendorPeriodicity::Annual);
        let prev_st = if contiguous {
            series.instant_at(annuals[idx - 1].0.end(), VendorPeriodicity::Annual)
        } else {
            None
        };

        // Separate streak running state from latest-year evaluability: when the
        // current year cannot be evaluated (gap or missing stocks/flows), clear
        // to `None` rather than emitting an observed `Some(0)`.
        if contiguous
            && let (Some(p_nd), Some(c_nd)) =
                (prev_st.and_then(net_debt_wide), st.and_then(net_debt_wide))
        {
            let paid_down = p_nd.sub(&c_nd).is_positive();
            deleverage_streak = Some(if paid_down {
                deleverage_streak.unwrap_or(0) + 1
            } else {
                0
            });
        } else {
            deleverage_streak = None;
        }

        // Fall back to FixedInterestExpense ONLY when CashInterestPaid is absent;
        // invalid CashInterestPaid (sign, unit, or temporal shape) fails closed.
        let cash_interest = match opt_nn_present(flows, M::CashInterestPaid) {
            Ok(Some(ci)) => Some(ci),
            Ok(None) => nn(flows, M::FixedInterestExpense),
            Err(()) => None,
        };
        if let (Some(ebit), Some(interest), Some(cur_st)) =
            (operating_income_wide(flows), cash_interest, st)
            && let (Some(sd), Some(ld)) =
                (nn(cur_st, M::ShortTermDebt), nn(cur_st, M::LongTermDebt))
        {
            let gross_debt = sum_w(&[sd.amount(), ld.amount()]);
            let sub_1x = gross_debt.is_positive()
                && interest.amount() > Decimal::ZERO
                && ebit.sub(&sw(interest.amount())).is_negative();
            let prev = if contiguous {
                zombie_streak.unwrap_or(0)
            } else {
                0
            };
            zombie_streak = Some(if sub_1x { prev + 1 } else { 0 });
        } else {
            zombie_streak = None;
        }

        let div_state = opt_nn_present(flows, M::CommonDividendsPaid);
        let ni = valid_money(flows, M::NetIncome);
        let net_issuance = opt_signed_or_zero(flows, M::NetCommonEquityIssuance);
        let pref_div = opt_nn_or_zero(flows, M::PreferredDividendsPaid);
        if let (Ok(Some(div)), Some(ni), Some(net_iss), Some(pref)) =
            (div_state, ni, net_issuance, pref_div)
        {
            total_payout = total_payout.add(&sw(div.amount())).sub(&sw(net_iss));
            total_common_earnings = total_common_earnings.add(&sw(ni.amount())).sub(&sw(pref));
            payout_years += 1;
        } else {
            payout_complete = false;
        }
    }

    let cumulative_payout =
        if payout_complete && payout_years >= 2 && total_common_earnings.is_positive() {
            signed_wide_ratio_to_binary64(total_payout, total_common_earnings)
        } else {
            None
        };
    (deleverage_streak, zombie_streak, cumulative_payout)
}

fn latest_minus_median_exact(
    series: &[ExactRatio],
    latest: Option<&ExactRatio>,
) -> Option<Binary64Scalar> {
    if series.len() < 2 {
        return None;
    }
    let latest = latest?;
    let med = ExactRatio::median(series)?;
    latest.sub(&med).to_binary64()
}

fn median_absolute_deviation_exact(series: &[ExactRatio]) -> Option<Binary64Scalar> {
    if series.len() < 2 {
        return None;
    }
    let med = ExactRatio::median(series)?;
    let deviations: Vec<ExactRatio> = series.iter().map(|v| v.sub(&med).abs()).collect();
    ExactRatio::median(&deviations)?.to_binary64()
}

type RegimeExtTuple = (
    Binary64Scalar,
    Option<Binary64Scalar>,
    Option<bool>,
    Option<bool>,
);

fn extract_v2_regime(series: &V2FirmSeries<'_>, bs_stocks: Option<&V2MetricMap>) -> RegimeExtTuple {
    use CanonicalFundamentalMetric as M;
    let cov = signed_wide_ratio_to_binary64(
        SignedWide::from_usize(series.valid_canonical_seen.len()),
        SignedWide::from_usize(CanonicalFundamentalMetric::ALL.len()),
    )
    .unwrap_or(Binary64Scalar::ZERO);

    let mut age_sum = 0_i128;
    let mut age_count = 0_usize;
    for obs in &series.observations {
        let avail = match obs.resolution() {
            scuro::AppliedPanelCollision::Unique | scuro::AppliedPanelCollision::Precedence => obs
                .selected_provenance()
                .map(scuro::NormalizedObservationProvenance::observed_at),
            scuro::AppliedPanelCollision::Sum => obs
                .provenance()
                .map(scuro::NormalizedObservationProvenance::observed_at)
                .max(),
        };
        if let Some(ts) = avail {
            age_sum += i128::from(
                ts.utc_date()
                    .days_since(obs.coordinate().economic_time().end()),
            );
            age_count += 1;
        }
    }
    #[allow(clippy::cast_precision_loss)]
    let mean_age = (age_count > 0)
        .then(|| Binary64Scalar::try_new(age_sum as f64 / age_count as f64))
        .flatten();

    let has_lifo = bs_stocks
        .and_then(|st| nn(st, M::LifoReserve))
        .map(|v| v.amount() > Decimal::ZERO);
    let has_leases = bs_stocks.and_then(|st| {
        match (
            opt_nn_present(st, M::LeaseLiabilities),
            opt_nn_present(st, M::RightOfUseAssets),
        ) {
            (Ok(Some(l)), Ok(Some(r))) => {
                Some(l.amount() > Decimal::ZERO || r.amount() > Decimal::ZERO)
            }
            (Ok(Some(l)), Ok(None)) => Some(l.amount() > Decimal::ZERO),
            (Ok(None), Ok(Some(r))) => Some(r.amount() > Decimal::ZERO),
            (Ok(None), Ok(None)) | (Err(()), _) | (_, Err(())) => None,
        }
    });

    (cov, mean_age, has_lifo, has_leases)
}

fn assign_v2_cross_section_ranks(
    base_snaps: &[SixHeadFirmSnapshot],
    extensions: &mut [CorporateV2HeadExtensions],
    metadata: &CrossSectionMetadata,
    cutoff: KnowledgeTime,
) {
    let guard = metadata.archetype_guard();
    let partitions: Vec<Option<Option<FirmAccountingArchetype>>> = base_snaps
        .iter()
        .map(|snap| {
            let Some((_, policy)) = guard else {
                return Some(None);
            };
            match metadata.archetype_at(snap.firm(), cutoff.utc_date(), cutoff) {
                Some(arch) => Some(Some(arch)),
                None if policy.permits_industrial_floors(None) => {
                    Some(Some(FirmAccountingArchetype::IndustrialCommercial))
                }
                None => None,
            }
        })
        .collect();

    let mut partition_counts: BTreeMap<Option<FirmAccountingArchetype>, usize> = BTreeMap::new();
    for key in partitions.iter().flatten() {
        *partition_counts.entry(*key).or_insert(0) += 1;
    }

    let margin_vals: Vec<Option<Binary64Scalar>> = base_snaps
        .iter()
        .map(|s| s.flow().operating_margin())
        .collect();
    let rotc_vals: Vec<Option<Binary64Scalar>> = base_snaps
        .iter()
        .map(|s| s.cycle().average_return_on_total_capital())
        .collect();
    let current_vals: Vec<Option<Binary64Scalar>> = base_snaps
        .iter()
        .map(|s| s.structure().current_ratio())
        .collect();
    let debt_vals: Vec<Option<Binary64Scalar>> = base_snaps
        .iter()
        .map(|s| s.structure().total_debt_to_total_capital())
        .collect();
    let gp_vals: Vec<Option<Binary64Scalar>> = extensions
        .iter()
        .map(|e| e.gross_profit_to_tangible_assets)
        .collect();
    let paydown_vals: Vec<Option<Binary64Scalar>> = extensions
        .iter()
        .map(|e| e.prior_year_net_debt_paydown_to_assets)
        .collect();

    let margin_ranks = compute_partitioned_percentile_ranks(&margin_vals, &partitions);
    let rotc_ranks = compute_partitioned_percentile_ranks(&rotc_vals, &partitions);
    let current_ranks = compute_partitioned_percentile_ranks(&current_vals, &partitions);
    let debt_ranks = compute_partitioned_percentile_ranks(&debt_vals, &partitions);
    let gp_ranks = compute_partitioned_percentile_ranks(&gp_vals, &partitions);
    let paydown_ranks = compute_partitioned_percentile_ranks(&paydown_vals, &partitions);

    for (idx, ext) in extensions.iter_mut().enumerate() {
        ext.sector_peer_count = partitions[idx]
            .and_then(|key| partition_counts.get(&key).copied())
            .unwrap_or(0);
        ext.operating_margin_rank = margin_ranks[idx];
        ext.return_on_total_capital_rank = rotc_ranks[idx];
        ext.current_ratio_rank = current_ranks[idx];
        ext.debt_to_capital_rank = debt_ranks[idx];
        ext.gross_profit_to_tangible_assets_rank = gp_ranks[idx];
        ext.net_debt_paydown_rank = paydown_ranks[idx];
    }
}

fn compute_v2_digest(
    firm: &FirmId,
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    fused: &[Binary64Scalar; V2_FUSED_LATENT_DIM],
) -> LatentStateDigestV2 {
    let mut hasher = Sha256::new();
    hasher.update(b"chiaroscuro.clero.latent_v2\0");
    hasher.update(V2_FEATURE_SCHEMA_VERSION.to_le_bytes());
    let firm_bytes = firm.as_str().as_bytes();
    hasher.update((firm_bytes.len() as u64).to_le_bytes());
    hasher.update(firm_bytes);
    hasher.update(cutoff.as_unix_nanoseconds().to_le_bytes());
    hasher.update(profile_id.as_bytes());
    hasher.update(currency.as_str().as_bytes());
    for scalar in fused {
        hasher.update(scalar.to_bits().to_le_bytes());
    }
    let out = hasher.finalize();
    let mut bytes = [0_u8; 32];
    bytes.copy_from_slice(&out);
    LatentStateDigestV2(bytes)
}

fn bool_unit(flag: Option<bool>) -> Option<Binary64Scalar> {
    flag.map(|b| {
        if b {
            Binary64Scalar::ONE
        } else {
            Binary64Scalar::ZERO
        }
    })
}

fn count_scalar(count: Option<usize>) -> Option<Binary64Scalar> {
    #[allow(clippy::cast_precision_loss)]
    count.and_then(|v| Binary64Scalar::try_new(v as f64))
}

fn encode_v2_discrete_codes(
    base: &SixHeadFirmSnapshot,
) -> (
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
    Option<Binary64Scalar>,
) {
    let homogeneity = match base.cross_section().peer_homogeneity() {
        crate::PeerHomogeneity::Homogeneous => Some(Binary64Scalar::ONE),
        crate::PeerHomogeneity::Intermediate => Binary64Scalar::try_new(0.5),
        crate::PeerHomogeneity::Heterogeneous => Some(Binary64Scalar::ZERO),
        crate::PeerHomogeneity::Unspecified => None,
    };
    let near_cadence = if base.near_horizon().prior_period().is_some() {
        match base.near_horizon().cadence() {
            Some(VendorPeriodicity::Quarterly) => Some(Binary64Scalar::ONE),
            Some(VendorPeriodicity::Annual) => Some(Binary64Scalar::ZERO),
            None => None,
        }
    } else {
        None
    };
    let archetype = match base.regime().firm_archetype() {
        Some(FirmAccountingArchetype::IndustrialCommercial) => Some(Binary64Scalar::ZERO),
        Some(FirmAccountingArchetype::Bank) => Binary64Scalar::try_new(0.5),
        Some(FirmAccountingArchetype::Insurer) => Some(Binary64Scalar::ONE),
        None => None,
    };
    (homogeneity, near_cadence, archetype)
}

fn build_v2_slots(
    base: &SixHeadFirmSnapshot,
    ext: &CorporateV2HeadExtensions,
) -> [LatentFeatureSlot; V2_LATENT_SIGNAL_SLOTS] {
    let structure = base.structure();
    let flow = base.flow();
    let near = base.near_horizon();
    let cycle = base.cycle();
    let regime = base.regime();
    let (homogeneity_code, near_cadence, archetype_code) = encode_v2_discrete_codes(base);
    let sig = LatentFeatureSlot::from_optional_signal;
    let unit = LatentFeatureSlot::from_optional_unit;

    [
        sig(structure.current_ratio()),
        sig(structure.quick_ratio()),
        unit(structure.short_term_debt_to_current_liabilities()),
        sig(structure.total_debt_to_total_capital()),
        sig(structure.ncav_to_total_assets()),
        sig(structure.cash_asset_value_to_total_assets()),
        sig(ext.net_tangible_operating_assets_to_assets),
        unit(bool_unit(ext.is_customer_funded_float)),
        unit(ext.restricted_cash_share),
        sig(ext.non_operating_asset_share),
        unit(ext.structural_subordination_share),
        sig(ext.lease_liabilities_to_total_capital),
        sig(ext.preferred_arrears_to_capital),
        sig(flow.operating_margin()),
        sig(flow.depreciation_to_net_ppe()),
        sig(flow.capex_to_depreciation()),
        unit(bool_unit(flow.is_operating_deficit())),
        sig(flow.senior_coverage_multiple()),
        sig(flow.senior_shortfall_to_capital()),
        sig(flow.depreciation_to_revenue()),
        sig(flow.cash_conversion()),
        sig(ext.gross_margin),
        sig(ext.gross_profit_to_tangible_assets),
        sig(ext.operating_leverage_ratio),
        sig(ext.pre_tax_ronta),
        sig(ext.sbc_to_revenue),
        sig(ext.current_tax_share_of_total_tax),
        sig(ext.ebitda_less_capex_to_gross_debt),
        unit(near_cadence),
        sig(near.revenue_growth()),
        sig(near.operating_margin_change()),
        sig(near.inventory_to_revenue_change()),
        sig(near.receivables_to_revenue_change()),
        sig(near.non_operating_share_of_net_income()),
        sig(ext.gross_margin_change),
        sig(ext.prior_year_net_debt_paydown_to_assets),
        sig(ext.asset_growth_rate),
        sig(ext.ncav_to_assets_change),
        unit(cycle.deficit_year_fraction()),
        sig(cycle.modal_stability_ratio()),
        sig(cycle.average_return_on_total_capital()),
        sig(cycle.incremental_return_on_reinvested_capital()),
        sig(ext.operating_margin_vs_cycle_median),
        sig(ext.rotc_vs_cycle_median),
        sig(ext.gross_margin_mad),
        sig(count_scalar(ext.consecutive_deleveraging_years)),
        sig(count_scalar(ext.consecutive_sub_1x_interest_years)),
        sig(ext.cumulative_payout_ratio),
        unit(homogeneity_code),
        unit(ext.operating_margin_rank),
        unit(ext.return_on_total_capital_rank),
        unit(ext.current_ratio_rank),
        unit(ext.debt_to_capital_rank),
        unit(ext.gross_profit_to_tangible_assets_rank),
        unit(ext.net_debt_paydown_rank),
        unit(Some(regime.canonical_metric_coverage())),
        unit(Some(ext.v2_canonical_metric_coverage)),
        sig(ext.v2_mean_vendor_capture_age_days),
        unit(archetype_code),
        unit(bool_unit(ext.has_lifo_reserve)),
        unit(bool_unit(ext.has_capitalized_leases)),
    ]
}

#[cfg(test)]
#[path = "corporate_v2_tests.rs"]
mod tests;

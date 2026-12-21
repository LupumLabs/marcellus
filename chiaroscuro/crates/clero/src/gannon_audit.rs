use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};

use num_bigint::BigInt;
use num_traits::{Signed, ToPrimitive, Zero};
use scuro::{
    AppliedPanelCollision, CanonicalFundamentalMetric, CivilDate, Currency, Decimal,
    EconomicPeriod, EconomicTime, FirmAccountingArchetype, FirmId, KnowledgeTime,
    MAX_ANNUAL_PERIOD_DAYS, MAX_CYCLE_YEARS, MIN_ANNUAL_PERIOD_DAYS, MetricTemporalShape, Money,
    NonNegativeMoney, NormalizationProfileId, NormalizedObservation, VendorPeriodicity,
};
use serde::Serialize;

use crate::heads::extract::{is_valid_canonical_observation, resolve_period_cadence};
use crate::{CrossSectionMetadata, FeaturePanel};

#[derive(Debug, Clone, PartialEq, Eq)]
struct ExactRational {
    num: BigInt,
    den: BigInt,
}

impl ExactRational {
    fn new_reduced(mut num: BigInt, mut den: BigInt) -> Option<Self> {
        if den.is_zero() {
            return None;
        }
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        if num.is_zero() {
            return Some(Self {
                num,
                den: BigInt::from(1u8),
            });
        }
        let g = bigint_gcd(num.abs(), den.clone());
        Some(Self {
            num: num / &g,
            den: den / g,
        })
    }

    fn from_usize_ratio(num: usize, den: usize) -> Option<Self> {
        Self::new_reduced(BigInt::from(num), BigInt::from(den))
    }

    fn is_zero(&self) -> bool {
        self.num.is_zero()
    }

    fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    fn abs(&self) -> Self {
        Self {
            num: self.num.abs(),
            den: self.den.clone(),
        }
    }

    fn add(&self, rhs: &Self) -> Self {
        Self::new_reduced(
            &self.num * &rhs.den + &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
        .expect("product of non-zero denominators is non-zero")
    }

    fn sub(&self, rhs: &Self) -> Self {
        Self::new_reduced(
            &self.num * &rhs.den - &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
        .expect("product of non-zero denominators is non-zero")
    }

    fn div(&self, rhs: &Self) -> Option<Self> {
        if rhs.num.is_zero() {
            return None;
        }
        Self::new_reduced(&self.num * &rhs.den, &self.den * &rhs.num)
    }

    fn average(&self, rhs: &Self) -> Self {
        let sum = self.add(rhs);
        Self::new_reduced(sum.num, sum.den * BigInt::from(2u8))
            .expect("doubled non-zero denominator is non-zero")
    }

    fn median(values: &[Self]) -> Option<Self> {
        if values.is_empty() {
            return None;
        }
        let mut sorted = values.to_vec();
        sorted.sort();
        let mid = sorted.len() / 2;
        if sorted.len() % 2 == 1 {
            Some(sorted[mid].clone())
        } else {
            Some(sorted[mid - 1].average(&sorted[mid]))
        }
    }

    fn to_rounded_decimal(&self) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        let negative = self.num.is_negative();
        let abs_num = self.num.abs();
        let u96_max = BigInt::from((1u128 << 96) - 1);
        let int_part = &abs_num / &self.den;
        let int_rem = &abs_num % &self.den;
        if int_part > u96_max || (int_part == u96_max && !int_rem.is_zero()) {
            return None;
        }
        let abs_rat = Self {
            num: abs_num.clone(),
            den: self.den.clone(),
        };
        for scale in (0..=28u32).rev() {
            let scaled = &abs_num * pow10_bigint(scale);
            let q = &scaled / &self.den;
            let r = &scaled % &self.den;
            let twice_r = &r << 1usize;
            let round_up = match twice_r.cmp(&self.den) {
                Ordering::Greater => true,
                Ordering::Equal => q.bit(0),
                Ordering::Less => false,
            };
            let rounded_q = if round_up { q + 1u8 } else { q };
            if rounded_q <= u96_max {
                if scale < 28 {
                    let finer_scale = scale + 1;
                    let c_low_rat = Self::new_reduced(u96_max.clone(), pow10_bigint(finer_scale))?;
                    let c_high_rat = Self::new_reduced(rounded_q.clone(), pow10_bigint(scale))?;
                    if abs_rat >= c_low_rat && abs_rat <= c_high_rat {
                        let dist_low = abs_rat.sub(&c_low_rat);
                        let dist_high = c_high_rat.sub(&abs_rat);
                        if dist_low < dist_high {
                            return bigint_to_signed_decimal(&u96_max, finer_scale, negative);
                        }
                    }
                }
                return bigint_to_signed_decimal(&rounded_q, scale, negative);
            }
        }
        None
    }
}

impl Ord for ExactRational {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for ExactRational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn bigint_gcd(mut a: BigInt, mut b: BigInt) -> BigInt {
    while !b.is_zero() {
        let r = &a % &b;
        a = b;
        b = r;
    }
    a
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn decimal_scaled_bigint(value: Decimal) -> BigInt {
    let mut scaled = BigInt::from(value.mantissa());
    let shift = 28_u32.saturating_sub(value.scale());
    if shift > 0 {
        scaled *= pow10_bigint(shift);
    }
    scaled
}

fn bigint_to_signed_decimal(magnitude: &BigInt, scale: u32, negative: bool) -> Option<Decimal> {
    let mantissa_u128 = magnitude.to_u128()?;
    let mantissa = i128::try_from(mantissa_u128).ok()?;
    let signed = if negative { -mantissa } else { mantissa };
    Decimal::try_from_i128_with_scale(signed, scale)
        .ok()
        .map(|d| d.normalize())
}

/// Deterministic, strictly cutoff-pure Geoff Gannon quality audit over a
/// [`FeaturePanel`] and [`CrossSectionMetadata`].
///
/// Evaluates multi-year profitability persistence, margin stability and
/// cyclical overearning, multi-year organic cash conversion, capital-expenditure
/// intensity, capital-return-to-FCF discipline, latest PTRONCA and owned-land
/// intensity, and net share-repurchase consistency using exact
/// arbitrary-precision rational arithmetic.
///
/// This audit is purely additive and does not alter [`crate::SixHeadEncoder`]
/// or [`crate::SixHeadEncoderV2`] latent slots or digests.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct GannonQualityAudit {
    cutoff: KnowledgeTime,
    profile_id: NormalizationProfileId,
    currency: Currency,
    firms: Box<[FirmGannonQualityProfile]>,
}

impl GannonQualityAudit {
    /// Evaluate every firm in `panel` strictly using historical observations
    /// realized on or before `panel.as_of().utc_date()` and knowable by
    /// `panel.as_of()`.
    #[must_use]
    pub fn evaluate(panel: &FeaturePanel<'_>, metadata: &CrossSectionMetadata) -> Self {
        let source = panel.source();
        let cutoff = source.as_of();
        let cutoff_date = cutoff.utc_date();
        let by_firm = collect_audit_series(panel, cutoff_date);
        let empty = AuditFirmSeries::new();

        let firms: Vec<FirmGannonQualityProfile> = panel
            .firms()
            .map(|(_, firm)| {
                let series = by_firm.get(firm).unwrap_or(&empty);
                evaluate_firm_profile(firm, series, metadata, cutoff)
            })
            .collect();

        Self {
            cutoff,
            profile_id: source.profile_id(),
            currency: source.canonical_currency(),
            firms: firms.into_boxed_slice(),
        }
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
    pub fn firms(&self) -> &[FirmGannonQualityProfile] {
        &self.firms
    }

    #[must_use]
    pub fn firm(&self, id: &FirmId) -> Option<&FirmGannonQualityProfile> {
        self.firms.iter().find(|entry| &entry.firm == id)
    }
}

/// Price-free Geoff Gannon historical quality profile for one issuer at the
/// panel cutoff.
///
/// # Observation Window and Realized-History Purity
/// Only observations whose economic period or instant ended on or before
/// `cutoff.utc_date()` AND whose active source provenance was observed on or
/// after that economic end date (`observed_at.utc_date() >= economic_time.end()`)
/// are admitted, so unreplaced pre-period-end estimates never contaminate
/// realized history even after the cutoff passes the forecast period end.
/// Annual flow metrics span up to the trailing [`MAX_CYCLE_YEARS`] unambiguous,
/// non-overlapping realized annual durations.
///
/// # Archetype Gating
/// Industrial operating metrics (`ebit_*`, `gross_margin_*`,
/// `latest_to_median_ebit_margin`, `cash_conversion_*`, `capex_intensity_*`,
/// `cumulative_capital_return_to_organic_fcf`, `latest_ptronca`,
/// `is_negative_working_capital_float`, and
/// `non_depreciable_land_to_net_fixed_assets`) are gated by
/// [`CrossSectionMetadata::permits_industrial_floors`] so banks, insurers, and
/// rejected unregistered firms never receive misleading industrial ratios.
/// Universal bottom-line persistence (`net_income_*`) and monetary net
/// buyback discipline (`observed_equity_issuance_years`, `net_buyback_*`,
/// `is_net_repurchaser`) remain evaluated across all archetypes.
///
/// # Minimum Sample Sizes, Contiguity, and Optional-Zero Policy
/// * Consistency ratios and medians require at least 1 valid annual period;
///   MAD, relative dispersion, and `latest_to_median_ebit_margin` require at
///   least 2 valid periods (and an unambiguous current latest annual period).
/// * `cumulative_organic_fcf_to_ebit`, `cumulative_capital_return_to_organic_fcf`,
///   and `cumulative_capex_to_depreciation` require at least 2 complete,
///   strictly contiguous (`previous.end().next_day() == Some(next.start())`)
///   industrial-permitted annual periods with positive denominators.
/// * `latest_ptronca` implements `scuro::PtroncaSnapshot` (`(NetIncome +
///   IncomeTaxExpense) / (TotalAssets - CashAssets)`) over the unambiguous
///   latest realized annual period and matching annual balance-sheet instant;
///   `is_negative_working_capital_float` is evaluated independently.
/// * Supplementary disclosures `DeferredRevenue`, `IntangibleAmortization`, and
///   (within `cumulative_capital_return_to_organic_fcf`) `NetCommonEquityIssuance`
///   default to zero when absent and fail closed to `None` when present with an
///   invalid unit, sign, or temporal shape. By contrast,
///   `observed_equity_issuance_years`, `net_buyback_*`, and `is_net_repurchaser`
///   require explicit valid `NetCommonEquityIssuance` disclosures so omitted
///   lines never fabricate zero-issuance observations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FirmGannonQualityProfile {
    firm: FirmId,
    latest_as_of: Option<CivilDate>,
    archetype: Option<FirmAccountingArchetype>,
    industrial_metrics_permitted: bool,
    observed_annual_periods: usize,

    // Universal bottom-line profitability persistence.
    observed_net_income_years: usize,
    profitable_net_income_years: usize,
    net_income_profitability_consistency: Option<Decimal>,

    // Industrial EBIT persistence, margin stability, and overearning.
    observed_ebit_years: usize,
    profitable_ebit_years: usize,
    ebit_profitability_consistency: Option<Decimal>,
    ebit_margin_years: usize,
    ebit_margin_median: Option<Decimal>,
    ebit_margin_mad: Option<Decimal>,
    ebit_margin_relative_dispersion: Option<Decimal>,
    latest_to_median_ebit_margin: Option<Decimal>,

    // Industrial gross-margin stability.
    gross_margin_years: usize,
    gross_margin_median: Option<Decimal>,
    gross_margin_mad: Option<Decimal>,
    gross_margin_relative_dispersion: Option<Decimal>,

    // Industrial multi-year cash conversion, CapEx intensity, and capital return.
    cash_conversion_years: usize,
    cash_conversion_complete: bool,
    cumulative_organic_fcf_to_ebit: Option<Decimal>,
    cumulative_capital_return_to_organic_fcf: Option<Decimal>,
    capex_intensity_years: usize,
    cumulative_capex_to_depreciation: Option<Decimal>,

    // Industrial latest PTRONCA, float flag, and owned-land intensity.
    latest_ptronca: Option<Decimal>,
    is_negative_working_capital_float: Option<bool>,
    non_depreciable_land_to_net_fixed_assets: Option<Decimal>,

    // Universal monetary net-buyback discipline across observed annual periods.
    observed_equity_issuance_years: usize,
    net_buyback_years: usize,
    net_buyback_consistency: Option<Decimal>,
    is_net_repurchaser: Option<bool>,
}

impl FirmGannonQualityProfile {
    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn latest_as_of(&self) -> Option<CivilDate> {
        self.latest_as_of
    }

    #[must_use]
    pub const fn archetype(&self) -> Option<FirmAccountingArchetype> {
        self.archetype
    }

    #[must_use]
    pub const fn industrial_metrics_permitted(&self) -> bool {
        self.industrial_metrics_permitted
    }

    #[must_use]
    pub const fn observed_annual_periods(&self) -> usize {
        self.observed_annual_periods
    }

    #[must_use]
    pub const fn observed_net_income_years(&self) -> usize {
        self.observed_net_income_years
    }

    #[must_use]
    pub const fn profitable_net_income_years(&self) -> usize {
        self.profitable_net_income_years
    }

    #[must_use]
    pub const fn net_income_profitability_consistency(&self) -> Option<Decimal> {
        self.net_income_profitability_consistency
    }

    #[must_use]
    pub const fn observed_ebit_years(&self) -> usize {
        self.observed_ebit_years
    }

    #[must_use]
    pub const fn profitable_ebit_years(&self) -> usize {
        self.profitable_ebit_years
    }

    #[must_use]
    pub const fn ebit_profitability_consistency(&self) -> Option<Decimal> {
        self.ebit_profitability_consistency
    }

    #[must_use]
    pub const fn ebit_margin_years(&self) -> usize {
        self.ebit_margin_years
    }

    #[must_use]
    pub const fn ebit_margin_median(&self) -> Option<Decimal> {
        self.ebit_margin_median
    }

    #[must_use]
    pub const fn ebit_margin_mad(&self) -> Option<Decimal> {
        self.ebit_margin_mad
    }

    #[must_use]
    pub const fn ebit_margin_relative_dispersion(&self) -> Option<Decimal> {
        self.ebit_margin_relative_dispersion
    }

    #[must_use]
    pub const fn latest_to_median_ebit_margin(&self) -> Option<Decimal> {
        self.latest_to_median_ebit_margin
    }

    #[must_use]
    pub const fn gross_margin_years(&self) -> usize {
        self.gross_margin_years
    }

    #[must_use]
    pub const fn gross_margin_median(&self) -> Option<Decimal> {
        self.gross_margin_median
    }

    #[must_use]
    pub const fn gross_margin_mad(&self) -> Option<Decimal> {
        self.gross_margin_mad
    }

    #[must_use]
    pub const fn gross_margin_relative_dispersion(&self) -> Option<Decimal> {
        self.gross_margin_relative_dispersion
    }

    #[must_use]
    pub const fn cash_conversion_years(&self) -> usize {
        self.cash_conversion_years
    }

    #[must_use]
    pub const fn cash_conversion_complete(&self) -> bool {
        self.cash_conversion_complete
    }

    #[must_use]
    pub const fn cumulative_organic_fcf_to_ebit(&self) -> Option<Decimal> {
        self.cumulative_organic_fcf_to_ebit
    }

    #[must_use]
    pub const fn cumulative_capital_return_to_organic_fcf(&self) -> Option<Decimal> {
        self.cumulative_capital_return_to_organic_fcf
    }

    #[must_use]
    pub const fn capex_intensity_years(&self) -> usize {
        self.capex_intensity_years
    }

    #[must_use]
    pub const fn cumulative_capex_to_depreciation(&self) -> Option<Decimal> {
        self.cumulative_capex_to_depreciation
    }

    #[must_use]
    pub const fn latest_ptronca(&self) -> Option<Decimal> {
        self.latest_ptronca
    }

    #[must_use]
    pub const fn is_negative_working_capital_float(&self) -> Option<bool> {
        self.is_negative_working_capital_float
    }

    #[must_use]
    pub const fn non_depreciable_land_to_net_fixed_assets(&self) -> Option<Decimal> {
        self.non_depreciable_land_to_net_fixed_assets
    }

    #[must_use]
    pub const fn observed_equity_issuance_years(&self) -> usize {
        self.observed_equity_issuance_years
    }

    #[must_use]
    pub const fn net_buyback_years(&self) -> usize {
        self.net_buyback_years
    }

    #[must_use]
    pub const fn net_buyback_consistency(&self) -> Option<Decimal> {
        self.net_buyback_consistency
    }

    #[must_use]
    pub const fn is_net_repurchaser(&self) -> Option<bool> {
        self.is_net_repurchaser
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
enum AuditValue {
    Valid(Money),
    Invalid,
}

type AuditMetricMap = BTreeMap<CanonicalFundamentalMetric, AuditValue>;

fn has_valid(map: &AuditMetricMap) -> bool {
    map.values().any(|v| matches!(v, AuditValue::Valid(_)))
}

fn valid_money(map: &AuditMetricMap, metric: CanonicalFundamentalMetric) -> Option<Money> {
    match map.get(&metric).copied() {
        Some(AuditValue::Valid(m)) => Some(m),
        _ => None,
    }
}

fn nn(map: &AuditMetricMap, metric: CanonicalFundamentalMetric) -> Option<NonNegativeMoney> {
    valid_money(map, metric).and_then(|m| NonNegativeMoney::try_from(m).ok())
}

fn opt_nn_or_zero(map: &AuditMetricMap, metric: CanonicalFundamentalMetric) -> Option<Decimal> {
    match map.get(&metric).copied() {
        None => Some(Decimal::ZERO),
        Some(AuditValue::Valid(m)) => NonNegativeMoney::try_from(m)
            .ok()
            .map(NonNegativeMoney::amount),
        Some(AuditValue::Invalid) => None,
    }
}

fn opt_signed_or_zero(map: &AuditMetricMap, metric: CanonicalFundamentalMetric) -> Option<Decimal> {
    match map.get(&metric).copied() {
        None => Some(Decimal::ZERO),
        Some(AuditValue::Valid(m)) => Some(m.amount()),
        Some(AuditValue::Invalid) => None,
    }
}

fn operating_income_bigint(flows: &AuditMetricMap) -> Option<BigInt> {
    use CanonicalFundamentalMetric as M;
    match flows.get(&M::OperatingIncome).copied() {
        Some(AuditValue::Valid(ebit)) => return Some(decimal_scaled_bigint(ebit.amount())),
        Some(AuditValue::Invalid) => return None,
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

fn gross_profit_bigint(flows: &AuditMetricMap) -> Option<BigInt> {
    use CanonicalFundamentalMetric as M;
    let rev = nn(flows, M::Revenue)?;
    let cogs = nn(flows, M::CostOfGoodsSold)?;
    Some(decimal_scaled_bigint(rev.amount()) - decimal_scaled_bigint(cogs.amount()))
}

struct AuditFirmSeries {
    annual_instants: BTreeMap<CivilDate, AuditMetricMap>,
    quarterly_instants: BTreeMap<CivilDate, AuditMetricMap>,
    annual_durations: BTreeMap<EndOrderedPeriod, AuditMetricMap>,
}

impl AuditFirmSeries {
    const fn new() -> Self {
        Self {
            annual_instants: BTreeMap::new(),
            quarterly_instants: BTreeMap::new(),
            annual_durations: BTreeMap::new(),
        }
    }

    fn latest_instant(&self) -> Option<(CivilDate, &AuditMetricMap)> {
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
            (Some((&ad, _)), Some((&qd, qm))) if qd > ad => Some((qd, qm)),
            (Some((&ad, am)), _) => Some((ad, am)),
            (None, Some((&qd, qm))) => Some((qd, qm)),
            (None, None) => None,
        }
    }

    fn annual_instant_at(&self, date: CivilDate) -> Option<&AuditMetricMap> {
        self.annual_instants.get(&date).filter(|m| has_valid(m))
    }

    fn latest_valid_annual_end(&self) -> Option<CivilDate> {
        self.annual_durations
            .iter()
            .rev()
            .find(|(_, m)| has_valid(m))
            .map(|(k, _)| k.end)
    }

    fn cycle_annual_durations(&self) -> Vec<(EconomicPeriod, &AuditMetricMap)> {
        let mut counts: BTreeMap<CivilDate, usize> = BTreeMap::new();
        for (key, map) in &self.annual_durations {
            if has_valid(map) {
                *counts.entry(key.end).or_insert(0) += 1;
            }
        }
        let candidates: Vec<(EconomicPeriod, &AuditMetricMap)> = self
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

        let mut selected: Vec<(EconomicPeriod, &AuditMetricMap)> = candidates
            .into_iter()
            .zip(overlaps)
            .filter_map(|(cand, is_overlapping)| (!is_overlapping).then_some(cand))
            .collect();
        if selected.len() > MAX_CYCLE_YEARS {
            let drop_prefix = selected.len() - MAX_CYCLE_YEARS;
            selected.drain(..drop_prefix);
        }
        selected
    }
}

fn insert_audit_value(
    map: &mut AuditMetricMap,
    metric: CanonicalFundamentalMetric,
    val: AuditValue,
) {
    map.entry(metric)
        .and_modify(|existing| {
            if matches!(val, AuditValue::Invalid) {
                *existing = AuditValue::Invalid;
            }
        })
        .or_insert(val);
}

fn is_annual(period: EconomicPeriod) -> bool {
    let days = period.end().days_since(period.start()) + 1;
    (MIN_ANNUAL_PERIOD_DAYS..=MAX_ANNUAL_PERIOD_DAYS).contains(&days)
}

type InvalidDurationIndex =
    BTreeMap<FirmId, BTreeMap<CivilDate, BTreeSet<CanonicalFundamentalMetric>>>;

fn is_realized_observation(obs: &NormalizedObservation, cutoff_date: CivilDate) -> bool {
    let econ_end = obs.coordinate().economic_time().end();
    if econ_end > cutoff_date {
        return false;
    }
    match obs.resolution() {
        AppliedPanelCollision::Unique | AppliedPanelCollision::Precedence => obs
            .selected_provenance()
            .is_some_and(|prov| prov.observed_at().utc_date() >= econ_end),
        AppliedPanelCollision::Sum => {
            let mut saw_any = false;
            for prov in obs.provenance() {
                saw_any = true;
                if prov.observed_at().utc_date() < econ_end {
                    return false;
                }
            }
            saw_any
        }
    }
}

fn collect_audit_series(
    panel: &FeaturePanel<'_>,
    cutoff_date: CivilDate,
) -> BTreeMap<FirmId, AuditFirmSeries> {
    let mut by_firm: BTreeMap<FirmId, AuditFirmSeries> = BTreeMap::new();
    let mut invalid_annual_duration_by_end = InvalidDurationIndex::new();
    for (_, firm) in panel.firms() {
        by_firm.insert(firm.clone(), AuditFirmSeries::new());
    }
    for cell in panel.cells() {
        let obs = cell.observation();
        // Enforce strict realized-history purity: require both that the
        // economic period ended by `cutoff_date` and that active provenance was
        // observed on or after the economic end date so unreplaced pre-end
        // forecasts never leak into realized history at later cutoffs.
        if !is_realized_observation(obs, cutoff_date) {
            continue;
        }
        let coord = obs.coordinate();
        let Some(series) = by_firm.get_mut(coord.firm()) else {
            continue;
        };
        let Some(canonical) = CanonicalFundamentalMetric::from_analytical_metric_id(coord.metric())
        else {
            continue;
        };
        let value = if is_valid_canonical_observation(obs, canonical) {
            AuditValue::Valid(obs.value())
        } else {
            AuditValue::Invalid
        };
        let Some(cadence) = resolve_period_cadence(obs) else {
            continue;
        };
        record_audit_observation(
            series,
            &mut invalid_annual_duration_by_end,
            coord.firm(),
            coord.economic_time(),
            canonical,
            cadence,
            value,
        );
    }
    for (firm, by_date) in invalid_annual_duration_by_end {
        if let Some(series) = by_firm.get_mut(&firm) {
            for (key, map) in &mut series.annual_durations {
                if let Some(metrics) = by_date.get(&key.end) {
                    for &metric in metrics {
                        insert_audit_value(map, metric, AuditValue::Invalid);
                    }
                }
            }
        }
    }
    by_firm
}

fn record_audit_observation(
    series: &mut AuditFirmSeries,
    invalid_annual_duration_by_end: &mut InvalidDurationIndex,
    firm: &FirmId,
    econ_time: EconomicTime,
    canonical: CanonicalFundamentalMetric,
    cadence: VendorPeriodicity,
    value: AuditValue,
) {
    match (econ_time, canonical.temporal_shape(), cadence) {
        (
            EconomicTime::Instant { date },
            MetricTemporalShape::Instant,
            VendorPeriodicity::Annual,
        ) => {
            insert_audit_value(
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
            insert_audit_value(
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
            insert_audit_value(
                series
                    .annual_durations
                    .entry(EndOrderedPeriod::from_period(period))
                    .or_default(),
                canonical,
                value,
            );
        }
        // Wrong-shape instant reported as duration masks the corresponding
        // instant date as Invalid so optional-zero and share metrics fail closed.
        (
            EconomicTime::Duration { period },
            MetricTemporalShape::Instant,
            VendorPeriodicity::Annual,
        ) => {
            insert_audit_value(
                series.annual_instants.entry(period.end()).or_default(),
                canonical,
                AuditValue::Invalid,
            );
        }
        (
            EconomicTime::Duration { period },
            MetricTemporalShape::Instant,
            VendorPeriodicity::Quarterly,
        ) => {
            insert_audit_value(
                series.quarterly_instants.entry(period.end()).or_default(),
                canonical,
                AuditValue::Invalid,
            );
        }
        // Wrong-shape duration reported as annual instant masks matching annual
        // durations ending on that date.
        (
            EconomicTime::Instant { date },
            MetricTemporalShape::Duration,
            VendorPeriodicity::Annual,
        ) => {
            invalid_annual_duration_by_end
                .entry(firm.clone())
                .or_default()
                .entry(date)
                .or_default()
                .insert(canonical);
        }
        _ => {}
    }
}

struct MarginStabilitySummary {
    years: usize,
    median: Option<Decimal>,
    mad: Option<Decimal>,
    relative_dispersion: Option<Decimal>,
    latest_to_median: Option<Decimal>,
}

fn summarize_margin_series(
    ratios: &[ExactRational],
    latest: Option<&ExactRational>,
) -> MarginStabilitySummary {
    let years = ratios.len();
    let Some(med) = ExactRational::median(ratios) else {
        return MarginStabilitySummary {
            years,
            median: None,
            mad: None,
            relative_dispersion: None,
            latest_to_median: None,
        };
    };
    let median = med.to_rounded_decimal();
    let (mad, relative_dispersion) = if ratios.len() >= 2 {
        let devs: Vec<ExactRational> = ratios.iter().map(|v| v.sub(&med).abs()).collect();
        if let Some(mad_rat) = ExactRational::median(&devs) {
            let rel = if med.is_zero() {
                None
            } else {
                mad_rat.div(&med.abs()).and_then(|r| r.to_rounded_decimal())
            };
            (mad_rat.to_rounded_decimal(), rel)
        } else {
            (None, None)
        }
    } else {
        (None, None)
    };
    let latest_to_median = if ratios.len() >= 2 && med.is_positive() {
        latest.and_then(|l| l.div(&med).and_then(|r| r.to_rounded_decimal()))
    } else {
        None
    };
    MarginStabilitySummary {
        years,
        median,
        mad,
        relative_dispersion,
        latest_to_median,
    }
}

struct IndustrialAuditMetrics {
    observed_ebit_years: usize,
    profitable_ebit_years: usize,
    ebit_profitability_consistency: Option<Decimal>,
    ebit_margins: MarginStabilitySummary,
    gross_margins: MarginStabilitySummary,
    cash_conversion_years: usize,
    cash_conversion_complete: bool,
    cumulative_organic_fcf_to_ebit: Option<Decimal>,
    cumulative_capital_return_to_organic_fcf: Option<Decimal>,
    capex_intensity_years: usize,
    cumulative_capex_to_depreciation: Option<Decimal>,
    latest_ptronca: Option<Decimal>,
    is_negative_working_capital_float: Option<bool>,
    non_depreciable_land_to_net_fixed_assets: Option<Decimal>,
}

impl IndustrialAuditMetrics {
    fn masked() -> Self {
        let empty_margin = MarginStabilitySummary {
            years: 0,
            median: None,
            mad: None,
            relative_dispersion: None,
            latest_to_median: None,
        };
        Self {
            observed_ebit_years: 0,
            profitable_ebit_years: 0,
            ebit_profitability_consistency: None,
            ebit_margins: MarginStabilitySummary {
                years: 0,
                median: None,
                mad: None,
                relative_dispersion: None,
                latest_to_median: None,
            },
            gross_margins: empty_margin,
            cash_conversion_years: 0,
            cash_conversion_complete: false,
            cumulative_organic_fcf_to_ebit: None,
            cumulative_capital_return_to_organic_fcf: None,
            capex_intensity_years: 0,
            cumulative_capex_to_depreciation: None,
            latest_ptronca: None,
            is_negative_working_capital_float: None,
            non_depreciable_land_to_net_fixed_assets: None,
        }
    }
}

struct IndustrialEvalContext<'a> {
    firm: &'a FirmId,
    series: &'a AuditFirmSeries,
    annuals: &'a [(EconomicPeriod, &'a AuditMetricMap)],
    latest_valid_annual_end: Option<CivilDate>,
    latest_annual_is_current: bool,
    bs_instant: Option<(CivilDate, &'a AuditMetricMap)>,
    metadata: &'a CrossSectionMetadata,
    cutoff: KnowledgeTime,
}

struct IndustrialFlowAccum {
    observed_ebit_years: usize,
    profitable_ebit_years: usize,
    ebit_margin_ratios: Vec<ExactRational>,
    latest_ebit_margin: Option<ExactRational>,
    gross_margin_ratios: Vec<ExactRational>,
    cash_conversion_years: usize,
    sum_organic_fcf: BigInt,
    sum_cc_ebit: BigInt,
    cap_return_years: usize,
    sum_cap_return: BigInt,
    capex_intensity_years: usize,
    sum_capex: BigInt,
    sum_dep: BigInt,
}

fn collect_industrial_flows(
    ind_annuals: &[(EconomicPeriod, &AuditMetricMap)],
    ind_latest_is_current: bool,
) -> IndustrialFlowAccum {
    use CanonicalFundamentalMetric as M;
    let mut acc = IndustrialFlowAccum {
        observed_ebit_years: 0,
        profitable_ebit_years: 0,
        ebit_margin_ratios: Vec::new(),
        latest_ebit_margin: None,
        gross_margin_ratios: Vec::new(),
        cash_conversion_years: 0,
        sum_organic_fcf: BigInt::zero(),
        sum_cc_ebit: BigInt::zero(),
        cap_return_years: 0,
        sum_cap_return: BigInt::zero(),
        capex_intensity_years: 0,
        sum_capex: BigInt::zero(),
        sum_dep: BigInt::zero(),
    };
    let last_idx = ind_annuals.len().saturating_sub(1);
    for (idx, &(_, flows)) in ind_annuals.iter().enumerate() {
        if let Some(ebit) = operating_income_bigint(flows) {
            acc.observed_ebit_years += 1;
            if ebit.is_positive() {
                acc.profitable_ebit_years += 1;
            }
            if let Some(rev) = nn(flows, M::Revenue)
                && rev.amount() > Decimal::ZERO
                && let Some(r) =
                    ExactRational::new_reduced(ebit.clone(), decimal_scaled_bigint(rev.amount()))
            {
                if ind_latest_is_current && idx == last_idx {
                    acc.latest_ebit_margin = Some(r.clone());
                }
                acc.ebit_margin_ratios.push(r);
            }
            if let (Some(ocf), Some(capex)) = (
                valid_money(flows, M::OperatingCashFlow),
                nn(flows, M::CapitalExpenditures),
            ) {
                acc.cash_conversion_years += 1;
                acc.sum_organic_fcf +=
                    decimal_scaled_bigint(ocf.amount()) - decimal_scaled_bigint(capex.amount());
                acc.sum_cc_ebit += ebit;
                if let (Some(div), Some(net_iss)) = (
                    nn(flows, M::CommonDividendsPaid),
                    opt_signed_or_zero(flows, M::NetCommonEquityIssuance),
                ) {
                    acc.cap_return_years += 1;
                    acc.sum_cap_return +=
                        decimal_scaled_bigint(div.amount()) - decimal_scaled_bigint(net_iss);
                }
            }
        }
        if let (Some(gp), Some(rev)) = (gross_profit_bigint(flows), nn(flows, M::Revenue))
            && rev.amount() > Decimal::ZERO
            && let Some(r) = ExactRational::new_reduced(gp, decimal_scaled_bigint(rev.amount()))
        {
            acc.gross_margin_ratios.push(r);
        }
        if let (Some(capex), Some(dep)) = (
            nn(flows, M::CapitalExpenditures),
            nn(flows, M::DepreciationAndAmortizationPpe),
        ) {
            acc.capex_intensity_years += 1;
            acc.sum_capex += decimal_scaled_bigint(capex.amount());
            acc.sum_dep += decimal_scaled_bigint(dep.amount());
        }
    }
    acc
}

fn evaluate_industrial_metrics(ctx: &IndustrialEvalContext<'_>) -> IndustrialAuditMetrics {
    let ind_annuals: Vec<(EconomicPeriod, &AuditMetricMap)> = ctx
        .annuals
        .iter()
        .copied()
        .filter(|(p, _)| {
            ctx.metadata
                .permits_industrial_floors(ctx.firm, p.end(), ctx.cutoff)
        })
        .collect();
    let ind_latest_is_current = ctx.latest_annual_is_current
        && ind_annuals.last().map(|(p, _)| p.end()) == ctx.latest_valid_annual_end;
    let acc = collect_industrial_flows(&ind_annuals, ind_latest_is_current);

    let ind_contiguous = ind_annuals
        .windows(2)
        .all(|pair| pair[0].0.end().next_day() == Some(pair[1].0.start()));
    let cash_conversion_complete =
        ind_annuals.len() >= 2 && ind_contiguous && acc.cash_conversion_years == ind_annuals.len();
    let cap_return_complete = cash_conversion_complete && acc.cap_return_years == ind_annuals.len();
    let capex_complete =
        ind_annuals.len() >= 2 && ind_contiguous && acc.capex_intensity_years == ind_annuals.len();
    let (latest_ptronca, is_negative_working_capital_float) = if ind_latest_is_current
        && let Some(&(latest_period, latest_flows)) = ind_annuals.last()
        && let Some(matching_stocks) = ctx.series.annual_instant_at(latest_period.end())
    {
        (
            compute_latest_ptronca(latest_flows, matching_stocks),
            compute_negative_working_capital_float(matching_stocks),
        )
    } else {
        (None, None)
    };

    IndustrialAuditMetrics {
        observed_ebit_years: acc.observed_ebit_years,
        profitable_ebit_years: acc.profitable_ebit_years,
        ebit_profitability_consistency: ExactRational::from_usize_ratio(
            acc.profitable_ebit_years,
            acc.observed_ebit_years,
        )
        .and_then(|r| r.to_rounded_decimal()),
        ebit_margins: summarize_margin_series(
            &acc.ebit_margin_ratios,
            acc.latest_ebit_margin.as_ref(),
        ),
        gross_margins: summarize_margin_series(&acc.gross_margin_ratios, None),
        cash_conversion_years: acc.cash_conversion_years,
        cash_conversion_complete,
        cumulative_organic_fcf_to_ebit: (cash_conversion_complete && acc.sum_cc_ebit.is_positive())
            .then(|| {
                ExactRational::new_reduced(acc.sum_organic_fcf.clone(), acc.sum_cc_ebit)
                    .and_then(|r| r.to_rounded_decimal())
            })
            .flatten(),
        cumulative_capital_return_to_organic_fcf: (cap_return_complete
            && acc.sum_organic_fcf.is_positive())
        .then(|| {
            ExactRational::new_reduced(acc.sum_cap_return, acc.sum_organic_fcf)
                .and_then(|r| r.to_rounded_decimal())
        })
        .flatten(),
        capex_intensity_years: acc.capex_intensity_years,
        cumulative_capex_to_depreciation: (capex_complete && acc.sum_dep.is_positive())
            .then(|| {
                ExactRational::new_reduced(acc.sum_capex, acc.sum_dep)
                    .and_then(|r| r.to_rounded_decimal())
            })
            .flatten(),
        latest_ptronca,
        is_negative_working_capital_float,
        non_depreciable_land_to_net_fixed_assets: compute_land_to_ppe(
            ctx.firm,
            ctx.bs_instant,
            ctx.metadata,
            ctx.cutoff,
        ),
    }
}

fn compute_land_to_ppe(
    firm: &FirmId,
    bs_instant: Option<(CivilDate, &AuditMetricMap)>,
    metadata: &CrossSectionMetadata,
    cutoff: KnowledgeTime,
) -> Option<Decimal> {
    use CanonicalFundamentalMetric as M;
    let (bs_date, stocks) = bs_instant?;
    if !metadata.permits_industrial_floors(firm, bs_date, cutoff) {
        return None;
    }
    let land = nn(stocks, M::NonDepreciableLand)?;
    let net_ppe = nn(stocks, M::NetFixedAssets)?;
    if net_ppe.amount() <= Decimal::ZERO || land.amount() > net_ppe.amount() {
        return None;
    }
    ExactRational::new_reduced(
        decimal_scaled_bigint(land.amount()),
        decimal_scaled_bigint(net_ppe.amount()),
    )
    .and_then(|r| r.to_rounded_decimal())
}

fn compute_latest_ptronca(flows: &AuditMetricMap, stocks: &AuditMetricMap) -> Option<Decimal> {
    use CanonicalFundamentalMetric as M;
    let net_income = valid_money(flows, M::NetIncome)?;
    let tax = valid_money(flows, M::IncomeTaxExpense)?;
    // Require CashAssets as valid non-negative so canonical total_assets is
    // complete and non_cash_assets == total_assets - cash_assets matches
    // scuro::PtroncaSnapshot.
    let _cash = nn(stocks, M::CashAssets)?;
    let rec = nn(stocks, M::Receivables)?;
    let inv = nn(stocks, M::Inventories)?;
    let other_curr = nn(stocks, M::OtherCurrentAssets)?;
    let net_ppe = nn(stocks, M::NetFixedAssets)?;
    let intangibles = nn(stocks, M::IntangibleAssets)?;

    let pre_tax_income =
        decimal_scaled_bigint(net_income.amount()) + decimal_scaled_bigint(tax.amount());
    let non_cash_assets = decimal_scaled_bigint(rec.amount())
        + decimal_scaled_bigint(inv.amount())
        + decimal_scaled_bigint(other_curr.amount())
        + decimal_scaled_bigint(net_ppe.amount())
        + decimal_scaled_bigint(intangibles.amount());
    if !non_cash_assets.is_positive() {
        return None;
    }
    ExactRational::new_reduced(pre_tax_income, non_cash_assets).and_then(|r| r.to_rounded_decimal())
}

fn compute_negative_working_capital_float(stocks: &AuditMetricMap) -> Option<bool> {
    use CanonicalFundamentalMetric as M;
    let rec = nn(stocks, M::Receivables)?;
    let inv = nn(stocks, M::Inventories)?;
    let trade_liab = nn(stocks, M::TradeAndAccruedCurrentLiabilities)?;
    let def_rev = opt_nn_or_zero(stocks, M::DeferredRevenue)?;
    let ncoa = decimal_scaled_bigint(rec.amount()) + decimal_scaled_bigint(inv.amount())
        - decimal_scaled_bigint(trade_liab.amount())
        - decimal_scaled_bigint(def_rev);
    Some(!ncoa.is_positive())
}

struct BuybackDisciplineSummary {
    observed_equity_issuance_years: usize,
    net_buyback_years: usize,
    net_buyback_consistency: Option<Decimal>,
    is_net_repurchaser: Option<bool>,
}

fn evaluate_buyback_discipline(
    annuals: &[(EconomicPeriod, &AuditMetricMap)],
) -> BuybackDisciplineSummary {
    use CanonicalFundamentalMetric as M;
    let mut observed = 0_usize;
    let mut buyback_years = 0_usize;
    let mut cumulative_net_issuance = BigInt::zero();
    for &(_, flows) in annuals {
        if let Some(net_iss) = valid_money(flows, M::NetCommonEquityIssuance) {
            observed += 1;
            let scaled = decimal_scaled_bigint(net_iss.amount());
            if scaled.is_negative() {
                buyback_years += 1;
            }
            cumulative_net_issuance += scaled;
        }
    }
    let net_buyback_consistency = ExactRational::from_usize_ratio(buyback_years, observed)
        .and_then(|r| r.to_rounded_decimal());
    let is_net_repurchaser = (!annuals.is_empty() && observed == annuals.len())
        .then(|| cumulative_net_issuance.is_negative());
    BuybackDisciplineSummary {
        observed_equity_issuance_years: observed,
        net_buyback_years: buyback_years,
        net_buyback_consistency,
        is_net_repurchaser,
    }
}

fn evaluate_firm_profile(
    firm: &FirmId,
    series: &AuditFirmSeries,
    metadata: &CrossSectionMetadata,
    cutoff: KnowledgeTime,
) -> FirmGannonQualityProfile {
    use CanonicalFundamentalMetric as M;
    let annuals = series.cycle_annual_durations();
    let latest_valid_annual_end = series.latest_valid_annual_end();
    let latest_annual_is_current = latest_valid_annual_end.is_some()
        && annuals.last().map(|(p, _)| p.end()) == latest_valid_annual_end;

    let bs_instant = series.latest_instant();
    let latest_as_of = match (latest_valid_annual_end, bs_instant.map(|(d, _)| d)) {
        (Some(a), Some(b)) => Some(a.max(b)),
        (Some(a), None) => Some(a),
        (None, Some(b)) => Some(b),
        (None, None) => None,
    };
    let eval_date = latest_as_of.unwrap_or_else(|| cutoff.utc_date());
    let archetype = metadata.archetype_at(firm, eval_date, cutoff);
    let industrial_metrics_permitted = metadata.permits_industrial_floors(firm, eval_date, cutoff);

    let mut observed_net_income_years = 0_usize;
    let mut profitable_net_income_years = 0_usize;
    for &(_, flows) in &annuals {
        if let Some(ni) = valid_money(flows, M::NetIncome) {
            observed_net_income_years += 1;
            if ni.amount() > Decimal::ZERO {
                profitable_net_income_years += 1;
            }
        }
    }
    let net_income_profitability_consistency =
        ExactRational::from_usize_ratio(profitable_net_income_years, observed_net_income_years)
            .and_then(|r| r.to_rounded_decimal());

    let ind = if industrial_metrics_permitted {
        evaluate_industrial_metrics(&IndustrialEvalContext {
            firm,
            series,
            annuals: &annuals,
            latest_valid_annual_end,
            latest_annual_is_current,
            bs_instant,
            metadata,
            cutoff,
        })
    } else {
        IndustrialAuditMetrics::masked()
    };

    let buybacks = evaluate_buyback_discipline(&annuals);

    FirmGannonQualityProfile {
        firm: firm.clone(),
        latest_as_of,
        archetype,
        industrial_metrics_permitted,
        observed_annual_periods: annuals.len(),
        observed_net_income_years,
        profitable_net_income_years,
        net_income_profitability_consistency,
        observed_ebit_years: ind.observed_ebit_years,
        profitable_ebit_years: ind.profitable_ebit_years,
        ebit_profitability_consistency: ind.ebit_profitability_consistency,
        ebit_margin_years: ind.ebit_margins.years,
        ebit_margin_median: ind.ebit_margins.median,
        ebit_margin_mad: ind.ebit_margins.mad,
        ebit_margin_relative_dispersion: ind.ebit_margins.relative_dispersion,
        latest_to_median_ebit_margin: ind.ebit_margins.latest_to_median,
        gross_margin_years: ind.gross_margins.years,
        gross_margin_median: ind.gross_margins.median,
        gross_margin_mad: ind.gross_margins.mad,
        gross_margin_relative_dispersion: ind.gross_margins.relative_dispersion,
        cash_conversion_years: ind.cash_conversion_years,
        cash_conversion_complete: ind.cash_conversion_complete,
        cumulative_organic_fcf_to_ebit: ind.cumulative_organic_fcf_to_ebit,
        cumulative_capital_return_to_organic_fcf: ind.cumulative_capital_return_to_organic_fcf,
        capex_intensity_years: ind.capex_intensity_years,
        cumulative_capex_to_depreciation: ind.cumulative_capex_to_depreciation,
        latest_ptronca: ind.latest_ptronca,
        is_negative_working_capital_float: ind.is_negative_working_capital_float,
        non_depreciable_land_to_net_fixed_assets: ind.non_depreciable_land_to_net_fixed_assets,
        observed_equity_issuance_years: buybacks.observed_equity_issuance_years,
        net_buyback_years: buybacks.net_buyback_years,
        net_buyback_consistency: buybacks.net_buyback_consistency,
        is_net_repurchaser: buybacks.is_net_repurchaser,
    }
}

#[cfg(test)]
#[path = "gannon_audit_tests.rs"]
mod tests;

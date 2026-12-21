use std::collections::BTreeMap;

use burn_autodiff::Autodiff;
use burn_core::module::Module;
use burn_core::tensor::{Tensor, TensorData};
use burn_ndarray::{NdArray, NdArrayDevice};
use claro::{
    AdmissiblePeriodTransition, BurnTransitionModel, CausalTransitionExample,
    DeterministicUnitSampler, DriverBounds, EnsembleRolloutError, FREE_DRIVER_BOUNDS,
    FREE_DRIVER_COUNT, FirmEvaluationError, FirmEvaluationRequest, FirmFundamentalState,
    FirmFundamentalStateInput, FreeDriverIndex, FundamentalTrajectory, FundamentalTransitionModel,
    FundamentalWorldModelConfig, InsolvencyCalibrationError, InvalidNeuralDecoderConfig,
    InvalidTrainingConfig, InvalidTrajectoryEnsemble, InvalidWorldModelConfig, MAX_DECODER_DEPTH,
    MAX_DECODER_HIDDEN_DIM, MAX_DECODER_LATENT_DIM, MAX_PANEL_EVALUATION_PATHS,
    MAX_PANEL_EVALUATION_TRANSITIONS, MAX_SEQUENCE_HORIZON, MAX_TRAINING_EPOCHS, MIN_DECODER_DEPTH,
    MIN_DECODER_HIDDEN_DIM, MIN_DECODER_LATENT_DIM, NeuralDecoderSpec,
    NeuralTransitionDecoderConfig, NeuralTransitionError, PanelEvaluationRequest, PanelFirmSpec,
    PeerCohortContext, PeriodFlowProposal, RealizedHorizonLifecycleOutcome, ReversionTarget,
    STATE_FEATURE_DIM, SplitMixUnitSampler, TerminalFloorPolicy, TrainingExampleError,
    TrainingObjective, TrajectoryEnsemble, TrajectoryStatus, ValuationLens,
    WalkForwardFoldTrainingSet, WalkForwardTrainer, WalkForwardTrainingConfig,
    WalkForwardTrainingError, WalkForwardTrainingSpec, WorldModelCheckpoint,
    extract_state_features, hydrate_firm_from_panel,
};
use clero::{
    ActivationKind, CrossSectionMetadata, FeaturePanel, PeerAttentionConfig, PeerGroupId,
    PeerHomogeneity, PeerHomogeneityRevision, SixHeadEncoder, SixHeadNeuralEncoderConfig,
    SixHeadNeuralEncoderSpec, WalkForwardFold, WalkForwardSchedule,
};
use scuro::{
    AnalyticalPolarity, BalanceSheetSection, Basis, CanonicalFundamentalMetric, CivilDate,
    Currency, CurrencyResolutionCoordinate, CurrencyResolutionEvidence, CurrencyResolutionRevision,
    CurrencyResolutionStream, CurrencyResolutions, Decimal, DelistingReason, EconomicTime,
    EconomicTimeCoordinate, EconomicTimeEvidence, EconomicTimeRevision, EconomicTimeStream,
    EconomicTimes, EconomicValidity, EntityBindingEvidence, EntityBindingId, EntityBindingRevision,
    EntityBindingStream, EntityBindings, FirmId, FirmLifecycleRegistry, FirmLifecycleRevision,
    FirmLifecycleState, FiscalPeriod, IncomeStatementSection, InitialUsdNormalizationProfile,
    KnowledgeTime, LifecycleEvidence, LiquidationRealizationSchedule, MetricDisposition,
    MetricDispositionEntry, MetricDispositionKey, MetricDispositions, MetricMapping,
    MetricMeasurement, MetricTemporalShape, MonetaryTranslation, MonetaryUnitFamily, Month,
    NonNegativeMoney, NormalizationProfileVersion, NormalizedPanel, OutstandingShares,
    PanelCollisionPolicies, PeriodRatePolicyId, RealizationFactor, ShareQuantity, VendorDatasetId,
    VendorDecimal, VendorEntityKey, VendorFundamentalsHistory, VendorFundamentalsSelection,
    VendorId, VendorMetric, VendorMetricId, VendorMetricRole, VendorMetricSchemaId,
    VendorNumericContext, VendorNumericGrammar, VendorObservation, VendorPeriod, VendorPeriodId,
    VendorPeriodicity, VendorSource, VendorStatement, VendorStatementSection, VendorValueKind,
};

type CpuBackend = NdArray<f32>;
type DiffBackend = Autodiff<CpuBackend>;
type CpuBackendF64 = NdArray<f64>;
type DiffBackendF64 = Autodiff<CpuBackendF64>;

struct SplitMixSampler(u64);

impl SplitMixSampler {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }
}

impl DeterministicUnitSampler for SplitMixSampler {
    fn next_unit(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        #[allow(clippy::cast_precision_loss)]
        let unit = ((z >> 11) as f64) / ((1_u64 << 53) as f64);
        unit
    }
}

struct ConstantBadSampler(f64);

impl DeterministicUnitSampler for ConstantBadSampler {
    fn next_unit(&mut self) -> f64 {
        self.0
    }
}

fn kt(s: &str) -> KnowledgeTime {
    s.parse().unwrap()
}

fn date(y: u16, m: u8, d: u8) -> CivilDate {
    CivilDate::new(y, Month::new(m).unwrap(), d).unwrap()
}

fn annual_period(year: u16) -> FiscalPeriod {
    FiscalPeriod::new(date(year, 1, 1), date(year, 12, 31), Month::DECEMBER).unwrap()
}

fn test_shares() -> OutstandingShares {
    OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap())
}

fn test_lens() -> ValuationLens {
    ValuationLens::try_new(
        Decimal::from(12),
        Decimal::new(92, 2),
        LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::try_new(Decimal::new(80, 2)).unwrap(),
            inventories: RealizationFactor::try_new(Decimal::new(65, 2)).unwrap(),
            other_current_assets: RealizationFactor::ZERO,
            net_fixed_and_misc_tangible_assets: RealizationFactor::try_new(Decimal::new(15, 2))
                .unwrap(),
            intangible_assets: RealizationFactor::ZERO,
        },
        TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    )
    .unwrap()
}

#[derive(Clone)]
struct YearSnapshot {
    year: u16,
    filed_at: KnowledgeTime,
    include_bs: bool,
    include_is: bool,
    include_pref_div: bool,
    include_net_income: bool,
    lease_charges: &'static str,
    cash: &'static str,
    receivables: &'static str,
    inventories: &'static str,
    net_ppe: &'static str,
    trade_liab: &'static str,
    st_debt: &'static str,
    lt_debt: &'static str,
    common_equity: &'static str,
    revenue: &'static str,
    ebit: &'static str,
    dep: &'static str,
    capex: &'static str,
    interest: &'static str,
    tax: &'static str,
    net_income: &'static str,
    common_div: &'static str,
}

#[derive(Clone)]
struct QuarterlyBsSnapshot {
    period_end: CivilDate,
    filed_at: KnowledgeTime,
    cash: &'static str,
    st_debt: &'static str,
}

#[derive(Clone)]
struct FirmFixture {
    firm_id: &'static str,
    entity_key: &'static str,
    years: Vec<YearSnapshot>,
    quarterly_bs: Vec<QuarterlyBsSnapshot>,
    post_cutoff_restatement: Option<(KnowledgeTime, u16, &'static str)>,
}

#[allow(clippy::too_many_lines)]
fn build_panel(cutoff: KnowledgeTime, fixtures: &[FirmFixture]) -> NormalizedPanel {
    build_panel_with_version(cutoff, "wf-test-v1", fixtures)
}

#[allow(clippy::too_many_lines)]
fn build_panel_with_version(
    cutoff: KnowledgeTime,
    profile_version: &str,
    fixtures: &[FirmFixture],
) -> NormalizedPanel {
    use CanonicalFundamentalMetric as M;

    let build_annual_stmt =
        |entity_key: &str,
         dataset: &str,
         obs_at: KnowledgeTime,
         title: &str,
         section: VendorStatementSection,
         rows: &[(CanonicalFundamentalMetric, u16, &str)]| {
            let mut years: Vec<u16> = rows.iter().map(|(_, y, _)| *y).collect();
            years.sort_unstable();
            years.dedup();
            let periods: Vec<_> = years
                .iter()
                .map(|&y| {
                    VendorPeriod::annual(
                        VendorPeriodId::new(&format!("fy-{y}")).unwrap(),
                        date(y, 12, 31),
                    )
                })
                .collect();
            let mut by_metric: BTreeMap<CanonicalFundamentalMetric, Vec<(u16, &str)>> =
                BTreeMap::new();
            for &(m, y, v) in rows {
                by_metric.entry(m).or_default().push((y, v));
            }
            let mut metrics = Vec::new();
            let mut observations = Vec::new();
            for (metric, vals) in by_metric {
                let vm_id = VendorMetricId::new(metric.as_str()).unwrap();
                metrics.push(
                    VendorMetric::primary(
                        vm_id.clone(),
                        metric.as_str(),
                        title,
                        section,
                        VendorValueKind::Amount,
                    )
                    .unwrap(),
                );
                for &y in &years {
                    let pid = VendorPeriodId::new(&format!("fy-{y}")).unwrap();
                    let raw = vals.iter().find(|(yr, _)| *yr == y).unwrap().1;
                    observations.push(VendorObservation::numeric(
                        vm_id.clone(),
                        pid,
                        VendorDecimal::parse(
                            raw,
                            VendorNumericGrammar::ChiaroV1,
                            VendorNumericContext::Lexeme,
                        )
                        .unwrap(),
                    ));
                }
            }
            VendorStatement::try_new(
                VendorSource::new(
                    VendorId::new("chiaro").unwrap(),
                    VendorEntityKey::new(entity_key).unwrap(),
                    VendorDatasetId::new(dataset).unwrap(),
                    obs_at,
                ),
                VendorMetricSchemaId::new("wf-v1").unwrap(),
                title,
                VendorPeriodicity::Annual,
                metrics,
                periods,
                observations,
            )
            .unwrap()
        };

    let build_quarterly_bs = |entity_key: &str, dataset: &str, q: &QuarterlyBsSnapshot| {
        let pid = VendorPeriodId::new(&format!(
            "q-{}-{:02}",
            q.period_end.year(),
            q.period_end.month().number()
        ))
        .unwrap();
        let rows = [
            (M::CashAssets, q.cash),
            (M::Receivables, "$200"),
            (M::Inventories, "$200"),
            (M::OtherCurrentAssets, "$0"),
            (M::NetFixedAssets, "$800"),
            (M::IntangibleAssets, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, "$200"),
            (M::ShortTermDebt, q.st_debt),
            (M::LongTermDebt, "$200"),
            (M::OtherNonCurrentLiabilities, "$0"),
            (M::PriorEquityClaims, "$0"),
            (M::CommonBookEquity, "$1200"),
        ];
        let mut metrics = Vec::new();
        let mut observations = Vec::new();
        for (metric, raw) in rows {
            let vm_id = VendorMetricId::new(metric.as_str()).unwrap();
            metrics.push(
                VendorMetric::primary(
                    vm_id.clone(),
                    metric.as_str(),
                    "Balance Sheet",
                    VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
                    VendorValueKind::Amount,
                )
                .unwrap(),
            );
            observations.push(VendorObservation::numeric(
                vm_id,
                pid.clone(),
                VendorDecimal::parse(
                    raw,
                    VendorNumericGrammar::ChiaroV1,
                    VendorNumericContext::Lexeme,
                )
                .unwrap(),
            ));
        }
        VendorStatement::try_new(
            VendorSource::new(
                VendorId::new("chiaro").unwrap(),
                VendorEntityKey::new(entity_key).unwrap(),
                VendorDatasetId::new(dataset).unwrap(),
                q.filed_at,
            ),
            VendorMetricSchemaId::new("wf-v1").unwrap(),
            "Balance Sheet",
            VendorPeriodicity::Quarterly,
            metrics,
            vec![VendorPeriod::quarterly(pid, q.period_end)],
            observations,
        )
        .unwrap()
    };

    let mut all_stmts = Vec::new();
    let mut histories = Vec::new();
    let mut bindings = Vec::new();

    for fixture in fixtures {
        let mut firm_stmts = Vec::new();
        for snap in &fixture.years {
            if snap.include_bs {
                let bs_rows = [
                    (M::CashAssets, snap.year, snap.cash),
                    (M::Receivables, snap.year, snap.receivables),
                    (M::Inventories, snap.year, snap.inventories),
                    (M::OtherCurrentAssets, snap.year, "$0"),
                    (M::NetFixedAssets, snap.year, snap.net_ppe),
                    (M::IntangibleAssets, snap.year, "$0"),
                    (
                        M::TradeAndAccruedCurrentLiabilities,
                        snap.year,
                        snap.trade_liab,
                    ),
                    (M::ShortTermDebt, snap.year, snap.st_debt),
                    (M::LongTermDebt, snap.year, snap.lt_debt),
                    (M::OtherNonCurrentLiabilities, snap.year, "$0"),
                    (M::PriorEquityClaims, snap.year, "$0"),
                    (M::CommonBookEquity, snap.year, snap.common_equity),
                ];
                firm_stmts.push(build_annual_stmt(
                    fixture.entity_key,
                    &format!("bs-fy{}", snap.year),
                    snap.filed_at,
                    "Balance Sheet",
                    VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
                    &bs_rows,
                ));
            }
            if snap.include_is {
                let mut is_rows = vec![
                    (M::Revenue, snap.year, snap.revenue),
                    (M::OperatingIncome, snap.year, snap.ebit),
                    (M::DepreciationAndAmortizationPpe, snap.year, snap.dep),
                    (M::CapitalExpenditures, snap.year, snap.capex),
                    (M::FixedInterestExpense, snap.year, snap.interest),
                    (M::LeaseEquivalentCharges, snap.year, snap.lease_charges),
                    (M::IncomeTaxExpense, snap.year, snap.tax),
                    (M::CommonDividendsPaid, snap.year, snap.common_div),
                ];
                if snap.include_net_income {
                    is_rows.push((M::NetIncome, snap.year, snap.net_income));
                }
                if snap.include_pref_div {
                    is_rows.push((M::PreferredDividendsPaid, snap.year, "$0"));
                }
                firm_stmts.push(build_annual_stmt(
                    fixture.entity_key,
                    &format!("is-fy{}", snap.year),
                    snap.filed_at,
                    "Income Statement",
                    VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
                    &is_rows,
                ));
            }
        }

        for (idx, q) in fixture.quarterly_bs.iter().enumerate() {
            firm_stmts.push(build_quarterly_bs(
                fixture.entity_key,
                &format!("bs-q-{idx}"),
                q,
            ));
        }

        if let Some((future_kt, restate_year, restated_cash)) = fixture.post_cutoff_restatement {
            let restated = [(M::CashAssets, restate_year, restated_cash)];
            firm_stmts.push(build_annual_stmt(
                fixture.entity_key,
                &format!("bs-fy{restate_year}-restated"),
                future_kt,
                "Balance Sheet",
                VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
                &restated,
            ));
        }

        all_stmts.extend(firm_stmts.iter().cloned());
        histories.push(VendorFundamentalsHistory::try_new(firm_stmts).unwrap());
        bindings.push(
            EntityBindingStream::try_new(
                VendorId::new("chiaro").unwrap(),
                VendorEntityKey::new(fixture.entity_key).unwrap(),
                EntityBindingId::new("primary").unwrap(),
                [EntityBindingRevision::bind(
                    kt("2020-01-01T00:00:00Z"),
                    EntityBindingEvidence::new("reg:v1").unwrap(),
                    FirmId::new(fixture.firm_id).unwrap(),
                    EconomicValidity::unbounded(),
                )],
            )
            .unwrap(),
        );
    }

    let mut dispositions: BTreeMap<MetricDispositionKey, MetricDispositionEntry> = BTreeMap::new();
    let mut times = Vec::new();
    let mut currencies = Vec::new();
    for stmt in &all_stmts {
        for bound in stmt.bound_observations() {
            let metric = CanonicalFundamentalMetric::from_canonical_str(
                bound.observation().metric().as_str(),
            )
            .unwrap();
            let key = MetricDispositionKey::new(
                stmt.source().vendor().clone(),
                stmt.metric_schema().clone(),
                stmt.kind(),
                bound.observation().metric().clone(),
            );
            let translation = match metric.temporal_shape() {
                MetricTemporalShape::Instant => MonetaryTranslation::InstantClosing,
                MetricTemporalShape::Duration => MonetaryTranslation::Duration {
                    rate_policy: PeriodRatePolicyId::new("annual-mean-v1").unwrap(),
                },
            };
            dispositions.entry(key.clone()).or_insert_with(|| {
                MetricDispositionEntry::new(
                    key,
                    MetricDisposition::Map(
                        MetricMapping::try_new(
                            metric.analytical_metric_id(),
                            VendorMetricRole::Primary {
                                value_kind: VendorValueKind::Amount,
                            },
                            MetricMeasurement::Monetary {
                                unit: MonetaryUnitFamily::Amount,
                                translation,
                            },
                            AnalyticalPolarity::Preserve,
                        )
                        .unwrap(),
                    ),
                )
            });
            let period_end = bound.period().period_end().unwrap();
            let econ_time = match metric.temporal_shape() {
                MetricTemporalShape::Instant => EconomicTime::instant(period_end),
                MetricTemporalShape::Duration => {
                    EconomicTime::duration(date(period_end.year(), 1, 1), period_end).unwrap()
                }
            };
            times.push(
                EconomicTimeStream::try_new(
                    EconomicTimeCoordinate::for_observation(bound),
                    [EconomicTimeRevision::set(
                        stmt.source().observed_at(),
                        EconomicTimeEvidence::new("cal:v1").unwrap(),
                        econ_time,
                    )],
                )
                .unwrap(),
            );
            currencies.push(
                CurrencyResolutionStream::try_new(
                    CurrencyResolutionCoordinate::for_observation(bound).unwrap(),
                    [CurrencyResolutionRevision::resolve(
                        stmt.source().observed_at(),
                        CurrencyResolutionEvidence::new("fx:usd").unwrap(),
                        Currency::USD,
                        EconomicValidity::unbounded(),
                    )],
                )
                .unwrap(),
            );
        }
    }

    let profile = InitialUsdNormalizationProfile::try_new(
        NormalizationProfileVersion::new(profile_version).unwrap(),
        EntityBindings::try_new(bindings).unwrap(),
        MetricDispositions::try_new(dispositions.into_values()).unwrap(),
        EconomicTimes::try_new(times).unwrap(),
        CurrencyResolutions::try_new(currencies).unwrap(),
        PanelCollisionPolicies::default(),
    )
    .unwrap();

    let views: Vec<_> = histories
        .iter()
        .map(|h| match h.latest_known_at(cutoff) {
            VendorFundamentalsSelection::Available(v) => v,
            VendorFundamentalsSelection::Unavailable { .. } => panic!("view must exist"),
        })
        .collect();
    let view_refs: Vec<_> = views.iter().collect();
    NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), view_refs).unwrap()
}

#[allow(clippy::too_many_arguments)]
fn full_year(
    year: u16,
    filed_at: KnowledgeTime,
    cash: &'static str,
    receivables: &'static str,
    inventories: &'static str,
    net_ppe: &'static str,
    trade_liab: &'static str,
    st_debt: &'static str,
    lt_debt: &'static str,
    common_equity: &'static str,
    revenue: &'static str,
    ebit: &'static str,
    dep: &'static str,
    capex: &'static str,
    interest: &'static str,
    tax: &'static str,
    net_income: &'static str,
    common_div: &'static str,
) -> YearSnapshot {
    YearSnapshot {
        year,
        filed_at,
        include_bs: true,
        include_is: true,
        include_pref_div: true,
        include_net_income: true,
        lease_charges: "$0",
        cash,
        receivables,
        inventories,
        net_ppe,
        trade_liab,
        st_debt,
        lt_debt,
        common_equity,
        revenue,
        ebit,
        dep,
        capex,
        interest,
        tax,
        net_income,
        common_div,
    }
}

fn three_firm_multi_year_fixtures(with_post_train_mutation: bool) -> Vec<FirmFixture> {
    let restate = if with_post_train_mutation {
        Some((kt("2025-09-01T00:00:00Z"), 2024_u16, "$1"))
    } else {
        None
    };
    let fy2026_rev = if with_post_train_mutation {
        "$2400"
    } else {
        "$1300"
    };

    vec![
        FirmFixture {
            firm_id: "fallen-firm",
            entity_key: "ent-fallen",
            years: vec![
                full_year(
                    2022,
                    kt("2023-02-20T00:00:00Z"),
                    "$600",
                    "$200",
                    "$200",
                    "$800",
                    "$200",
                    "$100",
                    "$200",
                    "$1300",
                    "$1000",
                    "$40",
                    "$80",
                    "$80",
                    "$15",
                    "$5",
                    "$20",
                    "$5",
                ),
                full_year(
                    2023,
                    kt("2024-02-20T00:00:00Z"),
                    "$630",
                    "$210",
                    "$200",
                    "$810",
                    "$200",
                    "$80",
                    "$200",
                    "$1370",
                    "$1080",
                    "$108",
                    "$80",
                    "$90",
                    "$14",
                    "$18",
                    "$76",
                    "$15",
                ),
                full_year(
                    2024,
                    kt("2025-02-20T00:00:00Z"),
                    "$680",
                    "$220",
                    "$210",
                    "$820",
                    "$210",
                    "$60",
                    "$200",
                    "$1460",
                    "$1160",
                    "$150",
                    "$82",
                    "$92",
                    "$13",
                    "$27",
                    "$110",
                    "$22",
                ),
                full_year(
                    2025,
                    kt("2026-02-20T00:00:00Z"),
                    "$740",
                    "$230",
                    "$220",
                    "$830",
                    "$210",
                    "$40",
                    "$200",
                    "$1570",
                    "$1230",
                    "$172",
                    "$83",
                    "$93",
                    "$12",
                    "$32",
                    "$128",
                    "$26",
                ),
                full_year(
                    2026,
                    kt("2027-02-20T00:00:00Z"),
                    "$810",
                    "$240",
                    "$225",
                    "$840",
                    "$215",
                    "$20",
                    "$200",
                    "$1680",
                    fy2026_rev,
                    "$195",
                    "$84",
                    "$94",
                    "$11",
                    "$37",
                    "$147",
                    "$30",
                ),
            ],
            quarterly_bs: Vec::new(),
            post_cutoff_restatement: restate,
        },
        FirmFixture {
            firm_id: "honored-firm",
            entity_key: "ent-honored",
            years: vec![
                full_year(
                    2022,
                    kt("2023-02-20T00:00:00Z"),
                    "$500",
                    "$300",
                    "$250",
                    "$1000",
                    "$250",
                    "$50",
                    "$150",
                    "$1600",
                    "$2000",
                    "$520",
                    "$100",
                    "$110",
                    "$10",
                    "$102",
                    "$408",
                    "$100",
                ),
                full_year(
                    2023,
                    kt("2024-02-20T00:00:00Z"),
                    "$650",
                    "$310",
                    "$260",
                    "$1020",
                    "$260",
                    "$40",
                    "$150",
                    "$1790",
                    "$2100",
                    "$462",
                    "$102",
                    "$112",
                    "$9",
                    "$90",
                    "$363",
                    "$90",
                ),
                full_year(
                    2024,
                    kt("2025-02-20T00:00:00Z"),
                    "$780",
                    "$320",
                    "$260",
                    "$1040",
                    "$260",
                    "$30",
                    "$150",
                    "$1960",
                    "$2160",
                    "$410",
                    "$104",
                    "$114",
                    "$9",
                    "$80",
                    "$321",
                    "$80",
                ),
                full_year(
                    2025,
                    kt("2026-02-20T00:00:00Z"),
                    "$900",
                    "$325",
                    "$265",
                    "$1050",
                    "$265",
                    "$20",
                    "$150",
                    "$2105",
                    "$2220",
                    "$377",
                    "$105",
                    "$115",
                    "$8",
                    "$74",
                    "$295",
                    "$75",
                ),
                full_year(
                    2026,
                    kt("2027-02-20T00:00:00Z"),
                    "$1010",
                    "$330",
                    "$270",
                    "$1060",
                    "$270",
                    "$10",
                    "$150",
                    "$2240",
                    "$2280",
                    "$365",
                    "$106",
                    "$116",
                    "$8",
                    "$71",
                    "$286",
                    "$72",
                ),
            ],
            quarterly_bs: Vec::new(),
            post_cutoff_restatement: None,
        },
        FirmFixture {
            firm_id: "steady-firm",
            entity_key: "ent-steady",
            years: vec![
                full_year(
                    2022,
                    kt("2023-02-20T00:00:00Z"),
                    "$400",
                    "$250",
                    "$200",
                    "$900",
                    "$200",
                    "$80",
                    "$220",
                    "$1250",
                    "$1500",
                    "$225",
                    "$90",
                    "$95",
                    "$18",
                    "$41",
                    "$166",
                    "$50",
                ),
                full_year(
                    2023,
                    kt("2024-02-20T00:00:00Z"),
                    "$460",
                    "$260",
                    "$205",
                    "$910",
                    "$205",
                    "$60",
                    "$220",
                    "$1350",
                    "$1560",
                    "$234",
                    "$91",
                    "$96",
                    "$17",
                    "$43",
                    "$174",
                    "$52",
                ),
                full_year(
                    2024,
                    kt("2025-02-20T00:00:00Z"),
                    "$520",
                    "$265",
                    "$210",
                    "$920",
                    "$210",
                    "$40",
                    "$220",
                    "$1445",
                    "$1620",
                    "$243",
                    "$92",
                    "$97",
                    "$16",
                    "$45",
                    "$182",
                    "$55",
                ),
                full_year(
                    2025,
                    kt("2026-02-20T00:00:00Z"),
                    "$585",
                    "$270",
                    "$215",
                    "$930",
                    "$215",
                    "$20",
                    "$220",
                    "$1545",
                    "$1680",
                    "$252",
                    "$93",
                    "$98",
                    "$15",
                    "$47",
                    "$190",
                    "$57",
                ),
                full_year(
                    2026,
                    kt("2027-02-20T00:00:00Z"),
                    "$650",
                    "$275",
                    "$220",
                    "$940",
                    "$220",
                    "$10",
                    "$220",
                    "$1635",
                    "$1740",
                    "$261",
                    "$94",
                    "$99",
                    "$14",
                    "$49",
                    "$198",
                    "$60",
                ),
            ],
            quarterly_bs: Vec::new(),
            post_cutoff_restatement: None,
        },
    ]
}

fn peer_metadata() -> CrossSectionMetadata {
    let mut meta = CrossSectionMetadata::new();
    for firm in ["fallen-firm", "honored-firm", "steady-firm"] {
        meta.insert(
            FirmId::new(firm).unwrap(),
            PeerHomogeneityRevision::try_new(
                kt("2022-01-01T00:00:00Z"),
                "sic:3559",
                PeerHomogeneity::Homogeneous,
            )
            .unwrap(),
        )
        .unwrap();
    }
    meta
}

fn extract_cohort_examples(
    input_panel: &NormalizedPanel,
    outcome_panel: &NormalizedPanel,
    meta: &CrossSectionMetadata,
) -> Vec<CausalTransitionExample> {
    let encoded = SixHeadEncoder::encode(&FeaturePanel::extract(input_panel), meta);
    let shares = test_shares();
    let mut out = Vec::new();
    for state in encoded.latent_states() {
        let anchor =
            hydrate_firm_from_panel(input_panel, state.firm(), Basis::US_GAAP, shares).unwrap();
        out.push(
            CausalTransitionExample::extract_from_panels(state.clone(), &anchor, outcome_panel)
                .unwrap(),
        );
    }
    out
}

#[test]
#[allow(clippy::too_many_lines)]
fn neural_decoder_and_training_configs_validate_bounds_and_serde() {
    assert_eq!(
        NeuralTransitionDecoderConfig::standard(2, 16),
        Err(InvalidNeuralDecoderConfig::InvalidLatentDim {
            min: MIN_DECODER_LATENT_DIM,
            max: MAX_DECODER_LATENT_DIM,
        })
    );
    assert_eq!(
        NeuralTransitionDecoderConfig::standard(16, 2),
        Err(InvalidNeuralDecoderConfig::InvalidHiddenDim {
            min: MIN_DECODER_HIDDEN_DIM,
            max: MAX_DECODER_HIDDEN_DIM,
        })
    );
    assert_eq!(
        NeuralTransitionDecoderConfig::try_new(NeuralDecoderSpec {
            latent_dim: 16,
            hidden_dim: 16,
            depth: 0,
            activation: ActivationKind::Gelu,
            driver_bounds: DriverBounds::graham_dodd_standard(),
            min_logit_scale: 0.05,
            max_logit_scale: 2.0,
        }),
        Err(InvalidNeuralDecoderConfig::InvalidDepth {
            min: MIN_DECODER_DEPTH,
            max: MAX_DECODER_DEPTH,
        })
    );
    assert_eq!(
        NeuralTransitionDecoderConfig::try_new(NeuralDecoderSpec {
            latent_dim: 16,
            hidden_dim: 16,
            depth: 2,
            activation: ActivationKind::Silu,
            driver_bounds: DriverBounds::graham_dodd_standard(),
            min_logit_scale: 1.5,
            max_logit_scale: 1.5,
        }),
        Err(InvalidNeuralDecoderConfig::InvalidLogitScaleRange)
    );

    // DriverBounds enforces domain invariants per driver and revalidates on serde.
    let mut bad_rev = FREE_DRIVER_BOUNDS;
    bad_rev[FreeDriverIndex::RevenueGrowth.index()] = (-1.0, 0.5);
    assert_eq!(
        DriverBounds::try_new(bad_rev),
        Err(InvalidNeuralDecoderConfig::InvalidDriverBounds {
            driver: FreeDriverIndex::RevenueGrowth,
        })
    );
    let mut bad_margin = FREE_DRIVER_BOUNDS;
    bad_margin[FreeDriverIndex::OperatingMargin.index()] = (-0.5, 1.2);
    assert_eq!(
        DriverBounds::try_new(bad_margin),
        Err(InvalidNeuralDecoderConfig::InvalidDriverBounds {
            driver: FreeDriverIndex::OperatingMargin,
        })
    );
    let mut bad_tax = FREE_DRIVER_BOUNDS;
    bad_tax[FreeDriverIndex::EffectiveTaxRate.index()] = (-0.05, 0.5);
    assert_eq!(
        DriverBounds::try_new(bad_tax),
        Err(InvalidNeuralDecoderConfig::InvalidDriverBounds {
            driver: FreeDriverIndex::EffectiveTaxRate,
        })
    );
    let mut custom_arr = FREE_DRIVER_BOUNDS;
    custom_arr[FreeDriverIndex::RevenueGrowth.index()] = (-0.30, 0.45);
    custom_arr[FreeDriverIndex::CapexToDepreciationRatio.index()] = (0.10, 3.00);
    let custom_bounds = DriverBounds::try_new(custom_arr).unwrap();

    let dec_cfg = NeuralTransitionDecoderConfig::try_new(NeuralDecoderSpec {
        latent_dim: 12,
        hidden_dim: 16,
        depth: 3,
        activation: ActivationKind::Silu,
        driver_bounds: custom_bounds,
        min_logit_scale: 0.05,
        max_logit_scale: 1.8,
    })
    .unwrap();
    let dec_json = serde_json::to_string(&dec_cfg).unwrap();
    assert_eq!(
        serde_json::from_str::<NeuralTransitionDecoderConfig>(&dec_json).unwrap(),
        dec_cfg
    );
    for bad in [
        r#"{"latent_dim":2,"hidden_dim":16,"depth":2,"activation":"gelu","driver_bounds":[[-0.5,0.8],[-0.5,0.8],[0.0,1.0],[0.0,4.0],[0.0,0.25],[0.0,0.25],[0.0,0.5],[0.0,1.0],[0.0,1.0]],"min_logit_scale":0.05,"max_logit_scale":2.0}"#,
        r#"{"latent_dim":12,"hidden_dim":16,"depth":0,"activation":"gelu","driver_bounds":[[-0.5,0.8],[-0.5,0.8],[0.0,1.0],[0.0,4.0],[0.0,0.25],[0.0,0.25],[0.0,0.5],[0.0,1.0],[0.0,1.0]],"min_logit_scale":0.05,"max_logit_scale":2.0}"#,
        r#"{"latent_dim":12,"hidden_dim":16,"depth":2,"activation":"gelu","driver_bounds":[[-1.5,0.8],[-0.5,0.8],[0.0,1.0],[0.0,4.0],[0.0,0.25],[0.0,0.25],[0.0,0.5],[0.0,1.0],[0.0,1.0]],"min_logit_scale":0.05,"max_logit_scale":2.0}"#,
        r#"{"latent_dim":12,"hidden_dim":16,"depth":2,"activation":"gelu","driver_bounds":[[-0.5,0.8],[-0.5,0.8],[0.0,1.0],[0.0,4.0],[0.0,0.25],[0.0,0.25],[0.0,0.5],[0.0,1.0],[0.0,1.0]],"min_logit_scale":2.0,"max_logit_scale":1.0}"#,
        r#"{"latent_dim":12,"hidden_dim":16,"depth":2,"activation":"gelu","driver_bounds":[[-0.5,0.8],[-0.5,0.8],[0.0,1.0],[0.0,4.0],[0.0,0.25],[0.0,0.25],[0.0,0.5],[0.0,1.0],[0.0,1.0]],"min_logit_scale":0.05,"max_logit_scale":2.0,"extra":1}"#,
    ] {
        assert!(serde_json::from_str::<NeuralTransitionDecoderConfig>(bad).is_err());
    }

    let enc_cfg = SixHeadNeuralEncoderConfig::standard(8, 12).unwrap();
    let mismatch_enc = SixHeadNeuralEncoderConfig::standard(8, 16).unwrap();
    assert_eq!(
        FundamentalWorldModelConfig::try_new(mismatch_enc, dec_cfg),
        Err(InvalidWorldModelConfig::LatentDimensionMismatch {
            encoder_latent_dim: 16,
            decoder_latent_dim: 12,
        })
    );
    let wm_cfg = FundamentalWorldModelConfig::try_new(enc_cfg, dec_cfg).unwrap();
    let wm_json = serde_json::to_string(&wm_cfg).unwrap();
    assert_eq!(
        serde_json::from_str::<FundamentalWorldModelConfig>(&wm_json).unwrap(),
        wm_cfg
    );

    let base_train_spec = WalkForwardTrainingSpec {
        epochs: 10,
        learning_rate: 0.01,
        weight_decay: 1e-4,
        grad_clip_norm: Some(1.0),
        objective: TrainingObjective::GaussianNll,
        encoder_seed: 1,
        decoder_seed: 2,
    };
    assert_eq!(
        WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
            epochs: 0,
            ..base_train_spec
        }),
        Err(InvalidTrainingConfig::InvalidEpochs {
            limit: MAX_TRAINING_EPOCHS,
        })
    );
    assert_eq!(
        WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
            learning_rate: 0.0,
            ..base_train_spec
        }),
        Err(InvalidTrainingConfig::InvalidLearningRate)
    );
    assert_eq!(
        WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
            weight_decay: -0.1,
            ..base_train_spec
        }),
        Err(InvalidTrainingConfig::InvalidWeightDecay)
    );
    assert_eq!(
        WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
            grad_clip_norm: Some(0.0),
            ..base_train_spec
        }),
        Err(InvalidTrainingConfig::InvalidGradClipNorm)
    );
    assert_eq!(
        WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
            objective: TrainingObjective::Huber { delta: 0.0 },
            ..base_train_spec
        }),
        Err(InvalidTrainingConfig::InvalidHuberDelta)
    );
    assert!(serde_json::from_str::<TrainingObjective>(r#"{"kind":"huber","delta":-0.5}"#).is_err());
    let train_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
        objective: TrainingObjective::Huber { delta: 0.25 },
        ..base_train_spec
    })
    .unwrap();
    let train_json = serde_json::to_string(&train_cfg).unwrap();
    assert_eq!(
        serde_json::from_str::<WalkForwardTrainingConfig>(&train_json).unwrap(),
        train_cfg
    );

    // Minimum-width (3, 3) decoder preserves input sensitivity, bounded scales, and bounds.
    let device = NdArrayDevice::Cpu;
    let min_dec =
        NeuralTransitionDecoderConfig::standard(MIN_DECODER_LATENT_DIM, MIN_DECODER_HIDDEN_DIM)
            .unwrap()
            .init::<CpuBackend>(7, &device);
    let z = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(vec![0.1_f32, -0.5, 0.9, -0.8, 0.7, -0.2], [2, 3]),
        &device,
    );
    let s = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(vec![0.2_f32; 2 * STATE_FEATURE_DIM], [2, STATE_FEATURE_DIM]),
        &device,
    );
    let dist = min_dec.predict_distribution(z, s).unwrap();
    let scales: Vec<f32> = dist.logit_scale().to_data().to_vec().unwrap();
    assert!(scales.iter().all(|&sc| (0.05..=2.0).contains(&sc)));

    let drivers: Vec<f32> = dist.median_drivers().to_data().to_vec().unwrap();
    assert_eq!(drivers.len(), 2 * FREE_DRIVER_COUNT);
    assert_ne!(
        &drivers[..FREE_DRIVER_COUNT],
        &drivers[FREE_DRIVER_COUNT..],
        "minimum-width decoder must preserve distinct driver outputs"
    );
    for row in drivers.as_chunks::<FREE_DRIVER_COUNT>().0 {
        for (&val, &(lo, hi)) in row.iter().zip(FREE_DRIVER_BOUNDS.iter()) {
            assert!(val.is_finite() && val >= lo && val <= hi);
        }
    }

    // Zero temperature sample is bit-identical to median_drivers; positive temperature varies cleanly.
    let eps = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(
            vec![1.25_f32; 2 * FREE_DRIVER_COUNT],
            [2, FREE_DRIVER_COUNT],
        ),
        &device,
    );
    let zero_temp: Vec<f32> = dist
        .sample_drivers(eps.clone(), 0.0)
        .unwrap()
        .to_data()
        .to_vec()
        .unwrap();
    assert_eq!(zero_temp, drivers);
    let sampled: Vec<f32> = dist
        .sample_drivers(eps, 1.0)
        .unwrap()
        .to_data()
        .to_vec()
        .unwrap();
    assert_ne!(sampled, drivers);
    for row in sampled.as_chunks::<FREE_DRIVER_COUNT>().0 {
        for (&val, &(lo, hi)) in row.iter().zip(FREE_DRIVER_BOUNDS.iter()) {
            assert!(val.is_finite() && val >= lo && val <= hi);
        }
    }
}

#[test]
fn decoder_rejects_same_total_width_split_mismatch_and_non_finite_inputs() {
    let device = NdArrayDevice::Cpu;
    let dec = NeuralTransitionDecoderConfig::standard(8, 10)
        .unwrap()
        .init::<CpuBackend>(11, &device);

    // Same total width (7 + 9 == 8 + 8 == 16) must STILL fail closed!
    let z_7 = Tensor::<CpuBackend, 2>::zeros([1, 7], &device);
    let z_8 = Tensor::<CpuBackend, 2>::zeros([1, 8], &device);
    let s_8 = Tensor::<CpuBackend, 2>::zeros([1, STATE_FEATURE_DIM], &device);
    let s_9 = Tensor::<CpuBackend, 2>::zeros([1, STATE_FEATURE_DIM + 1], &device);

    assert_eq!(
        dec.predict_distribution(z_7, s_9.clone()).unwrap_err(),
        NeuralTransitionError::LatentDimensionMismatch {
            expected: 8,
            actual: 7,
        }
    );
    assert_eq!(
        dec.predict_distribution(z_8.clone(), s_9).unwrap_err(),
        NeuralTransitionError::InvalidStateFeatureWidth {
            expected: STATE_FEATURE_DIM,
            actual: STATE_FEATURE_DIM + 1,
        }
    );

    // Direct predict_distribution and sample_drivers reject NaN and infinity across every input.
    let valid_dist = dec.predict_distribution(z_8.clone(), s_8.clone()).unwrap();
    let eps_ok = Tensor::<CpuBackend, 2>::zeros([1, FREE_DRIVER_COUNT], &device);
    assert_eq!(
        valid_dist.sample_drivers(eps_ok.clone(), -0.1).unwrap_err(),
        NeuralTransitionError::InvalidTemperature
    );
    assert_eq!(
        valid_dist.sample_drivers(eps_ok, f32::NAN).unwrap_err(),
        NeuralTransitionError::InvalidTemperature
    );
    assert_eq!(
        valid_dist
            .sample_drivers(Tensor::<CpuBackend, 2>::zeros([1, 4], &device), 1.0)
            .unwrap_err(),
        NeuralTransitionError::MismatchedSampleShape
    );

    for bad in [f32::NAN, f32::INFINITY, f32::NEG_INFINITY] {
        let mut z_bad = vec![0.0_f32; 8];
        z_bad[0] = bad;
        assert_eq!(
            dec.predict_distribution(
                Tensor::from_data(TensorData::new(z_bad, [1, 8]), &device),
                s_8.clone(),
            )
            .unwrap_err(),
            NeuralTransitionError::NonFiniteInput
        );

        let mut s_bad = vec![0.0_f32; STATE_FEATURE_DIM];
        s_bad[0] = bad;
        assert_eq!(
            dec.predict_distribution(
                z_8.clone(),
                Tensor::from_data(TensorData::new(s_bad, [1, STATE_FEATURE_DIM]), &device),
            )
            .unwrap_err(),
            NeuralTransitionError::NonFiniteInput
        );

        let mut eps_bad = vec![0.0_f32; FREE_DRIVER_COUNT];
        eps_bad[0] = bad;
        assert_eq!(
            valid_dist
                .sample_drivers(
                    Tensor::from_data(TensorData::new(eps_bad, [1, FREE_DRIVER_COUNT]), &device),
                    1.0,
                )
                .unwrap_err(),
            NeuralTransitionError::NonFiniteInput
        );
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn decoder_record_load_synchronizes_dimensions_and_rollout_enforces_firm_and_cutoff_provenance() {
    let device = NdArrayDevice::Cpu;
    let small = NeuralTransitionDecoderConfig::standard(8, 10)
        .unwrap()
        .init::<CpuBackend>(11, &device);
    let large = NeuralTransitionDecoderConfig::standard(16, 24)
        .unwrap()
        .init::<CpuBackend>(22, &device);

    let z = Tensor::<CpuBackend, 2>::from_data(TensorData::new(vec![0.25_f32; 8], [1, 8]), &device);
    let s = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(vec![0.1_f32; STATE_FEATURE_DIM], [1, STATE_FEATURE_DIM]),
        &device,
    );
    let expected: Vec<f32> = small
        .predict_median_drivers(z.clone(), s.clone())
        .unwrap()
        .to_data()
        .to_vec()
        .unwrap();

    let loaded = large.load_record(small.into_record());
    assert_eq!(loaded.latent_dim(), 8);
    assert_eq!(loaded.hidden_dim(), 10);
    assert_eq!(loaded.depth(), 2);
    assert_eq!(loaded.driver_count(), FREE_DRIVER_COUNT);
    let actual: Vec<f32> = loaded
        .predict_median_drivers(z.clone(), s)
        .unwrap()
        .to_data()
        .to_vec()
        .unwrap();
    assert_eq!(actual, expected);

    // Anchor-bound rollout guards: firm mismatch, cutoff mismatch, bad sampler, currency mismatch.
    let fixtures = three_firm_multi_year_fixtures(false);
    let cutoff_2025 = kt("2025-04-01T00:00:00Z");
    let cutoff_2024 = kt("2024-04-01T00:00:00Z");
    let panel_2025 = build_panel(cutoff_2025, &fixtures);
    let panel_2024 = build_panel(cutoff_2024, &fixtures);
    let meta = peer_metadata();
    let enc_panel = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_2025), &meta);
    let neural_enc = SixHeadNeuralEncoderConfig::standard(6, 8)
        .unwrap()
        .init::<CpuBackend>(5, &device);
    let batch = neural_enc.encode_panel(&enc_panel, &device).unwrap();
    let shares = test_shares();

    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let honored_id = FirmId::new("honored-firm").unwrap();
    let fallen_2025 =
        hydrate_firm_from_panel(&panel_2025, &fallen_id, Basis::US_GAAP, shares).unwrap();
    let honored_2025 =
        hydrate_firm_from_panel(&panel_2025, &honored_id, Basis::US_GAAP, shares).unwrap();
    let fallen_2024 =
        hydrate_firm_from_panel(&panel_2024, &fallen_id, Basis::US_GAAP, shares).unwrap();

    assert_eq!(
        BurnTransitionModel::from_anchor_and_batch(&loaded, &batch, &fallen_2025, f32::NAN)
            .unwrap_err(),
        NeuralTransitionError::InvalidTemperature
    );
    assert_eq!(
        BurnTransitionModel::from_anchor_and_batch(&loaded, &batch, &fallen_2025, -0.1)
            .unwrap_err(),
        NeuralTransitionError::InvalidTemperature
    );

    let model =
        BurnTransitionModel::from_anchor_and_batch(&loaded, &batch, &fallen_2025, 0.5).unwrap();
    let periods_2025 = [
        annual_period(2025),
        annual_period(2026),
        annual_period(2027),
    ];

    // Same-currency cross-firm rollout fails closed with FirmMismatch.
    assert_eq!(
        FundamentalTrajectory::rollout(
            cutoff_2025,
            honored_2025.state().clone(),
            periods_2025,
            &model,
            &mut SplitMixSampler::new(1),
        )
        .unwrap_err(),
        claro::RolloutError::Model(NeuralTransitionError::FirmMismatch)
    );

    // Earlier-cutoff state rollout for the SAME firm fails closed with CutoffMismatch.
    assert_eq!(
        FundamentalTrajectory::rollout(
            cutoff_2024,
            fallen_2024.state().clone(),
            [annual_period(2024)],
            &model,
            &mut SplitMixSampler::new(1),
        )
        .unwrap_err(),
        claro::RolloutError::Model(NeuralTransitionError::CutoffMismatch {
            anchor: cutoff_2024,
            batch: cutoff_2025,
        })
    );

    // Invalid sampler draw fails closed.
    for bad_draw in [-0.01, 1.0, f64::NAN] {
        let mut bad_sampler = ConstantBadSampler(bad_draw);
        assert_eq!(
            FundamentalTrajectory::rollout(
                cutoff_2025,
                fallen_2025.state().clone(),
                periods_2025,
                &model,
                &mut bad_sampler,
            )
            .unwrap_err(),
            claro::RolloutError::Model(NeuralTransitionError::InvalidSamplerDraw)
        );
    }

    // Currency mismatch fails closed.
    let eur_rev = NonNegativeMoney::new(Decimal::from(1000), Currency::EUR).unwrap();
    let eur_model = BurnTransitionModel::try_new(
        &loaded,
        fallen_id,
        cutoff_2025,
        z,
        eur_rev,
        Decimal::new(10, 2),
        0.25,
    )
    .unwrap();
    assert_eq!(
        FundamentalTrajectory::rollout(
            cutoff_2025,
            fallen_2025.state().clone(),
            periods_2025,
            &eur_model,
            &mut SplitMixSampler::new(1),
        )
        .unwrap_err(),
        claro::RolloutError::Model(NeuralTransitionError::CurrencyMismatch {
            expected: Currency::EUR,
            actual: Currency::USD,
        })
    );

    // Determinism: identical seeds yield bit-identical trajectories.
    let traj_a = FundamentalTrajectory::rollout(
        cutoff_2025,
        fallen_2025.state().clone(),
        periods_2025,
        &model,
        &mut SplitMixSampler::new(777),
    )
    .unwrap();
    let traj_b = FundamentalTrajectory::rollout(
        cutoff_2025,
        fallen_2025.state().clone(),
        periods_2025,
        &model,
        &mut SplitMixSampler::new(777),
    )
    .unwrap();
    assert_eq!(traj_a, traj_b);
    assert!(matches!(
        traj_a.status(),
        TrajectoryStatus::GoingConcern | TrajectoryStatus::LiquidityInsolvency { .. }
    ));
}

#[test]
#[allow(clippy::too_many_lines)]
fn outcome_extraction_enforces_fresh_contiguous_annual_labels_strict_masking_and_annual_stocks() {
    let meta = CrossSectionMetadata::new();
    let shares = test_shares();
    let firm_id = FirmId::new("firm-edge").unwrap();

    // Case 1: Stale FY2023 balance sheet + already-known FY2024 flows at input_cutoff
    //         must NOT leak FY2024 as an outcome label!
    let mut y2023 = full_year(
        2023,
        kt("2024-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$100",
        "$200",
        "$1200",
        "$1000",
        "$100",
        "$80",
        "$80",
        "$15",
        "$17",
        "$68",
        "$20",
    );
    let mut y2024_is_only = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$550",
        "$210",
        "$200",
        "$810",
        "$200",
        "$40",
        "$200",
        "$1260",
        "$1100",
        "$120",
        "$80",
        "$85",
        "$14",
        "$21",
        "$85",
        "$25",
    );
    y2024_is_only.include_bs = false;

    let stale_fixture = vec![FirmFixture {
        firm_id: "firm-edge",
        entity_key: "ent-edge",
        years: vec![y2023.clone(), y2024_is_only],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let stale_in = build_panel(kt("2025-04-01T00:00:00Z"), &stale_fixture);
    let stale_out = build_panel(kt("2025-06-01T00:00:00Z"), &stale_fixture);
    let stale_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&stale_in), &meta);
    let stale_anchor =
        hydrate_firm_from_panel(&stale_in, &firm_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        CausalTransitionExample::extract_from_panels(
            stale_enc.latent_states()[0].clone(),
            &stale_anchor,
            &stale_out,
        )
        .unwrap_err(),
        TrainingExampleError::MisalignedBaselineStockDate {
            stock_as_of: date(2023, 12, 31),
            baseline_period_end: date(2024, 12, 31),
        }
    );

    // Case 2: June 2024 quarterly balance sheet paired with FY2023 annual revenue
    //         must fail closed with MisalignedBaselineStockDate.
    let q_june_fixture = vec![FirmFixture {
        firm_id: "firm-edge",
        entity_key: "ent-edge",
        years: vec![y2023.clone()],
        quarterly_bs: vec![QuarterlyBsSnapshot {
            period_end: date(2024, 6, 30),
            filed_at: kt("2024-08-01T00:00:00Z"),
            cash: "$510",
            st_debt: "$90",
        }],
        post_cutoff_restatement: None,
    }];
    let q_in = build_panel(kt("2024-09-01T00:00:00Z"), &q_june_fixture);
    let q_out = build_panel(kt("2025-04-01T00:00:00Z"), &q_june_fixture);
    let q_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&q_in), &meta);
    let q_anchor = hydrate_firm_from_panel(&q_in, &firm_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        CausalTransitionExample::extract_from_panels(
            q_enc.latent_states()[0].clone(),
            &q_anchor,
            &q_out,
        )
        .unwrap_err(),
        TrainingExampleError::MisalignedBaselineStockDate {
            stock_as_of: date(2024, 6, 30),
            baseline_period_end: date(2023, 12, 31),
        }
    );

    // Case 3: Missing intervening annual period (FY2023 -> FY2025 gap) fails closed
    //         with NonContiguousOutcomePeriod instead of recording 2-year growth as 1-year.
    let y2025 = full_year(
        2025,
        kt("2026-02-20T00:00:00Z"),
        "$600",
        "$220",
        "$210",
        "$820",
        "$210",
        "$30",
        "$200",
        "$1340",
        "$1300",
        "$150",
        "$82",
        "$90",
        "$12",
        "$28",
        "$110",
        "$30",
    );
    let gap_fixture = vec![FirmFixture {
        firm_id: "firm-edge",
        entity_key: "ent-edge",
        years: vec![y2023.clone(), y2025],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let gap_in = build_panel(kt("2024-04-01T00:00:00Z"), &gap_fixture);
    let gap_out = build_panel(kt("2026-04-01T00:00:00Z"), &gap_fixture);
    let gap_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&gap_in), &meta);
    let gap_anchor = hydrate_firm_from_panel(&gap_in, &firm_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        CausalTransitionExample::extract_from_panels(
            gap_enc.latent_states()[0].clone(),
            &gap_anchor,
            &gap_out,
        )
        .unwrap_err(),
        TrainingExampleError::NonContiguousOutcomePeriod {
            baseline_end: date(2023, 12, 31),
            actual_start: date(2025, 1, 1),
        }
    );

    // Case 4: Missing PreferredDividendsPaid leaves CommonDividendPayoutRatio MASKED OUT,
    //         while explicitly evidenced $0 marks it OBSERVED.
    // Case 5: Conflicting quarterly ShortTermDebt ($100) at 2024-12-31 does NOT overwrite
    //         annual ShortTermDebt ($40) when computing annual paydown fraction (0.60).
    y2023.include_pref_div = true;
    let mut y2024_no_pref = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$550",
        "$210",
        "$200",
        "$810",
        "$200",
        "$40",
        "$200",
        "$1260",
        "$1100",
        "$120",
        "$80",
        "$85",
        "$14",
        "$21",
        "$85",
        "$25",
    );
    y2024_no_pref.include_pref_div = false;
    let mut y2024_zero_pref = y2024_no_pref.clone();
    y2024_zero_pref.include_pref_div = true;

    let q_conflict = QuarterlyBsSnapshot {
        period_end: date(2024, 12, 31),
        filed_at: kt("2025-02-25T00:00:00Z"),
        cash: "$550",
        st_debt: "$100",
    };

    let no_pref_fixture = vec![FirmFixture {
        firm_id: "firm-edge",
        entity_key: "ent-edge",
        years: vec![y2023.clone(), y2024_no_pref],
        quarterly_bs: vec![q_conflict.clone()],
        post_cutoff_restatement: None,
    }];
    let zero_pref_fixture = vec![FirmFixture {
        firm_id: "firm-edge",
        entity_key: "ent-edge",
        years: vec![y2023, y2024_zero_pref],
        quarterly_bs: vec![q_conflict],
        post_cutoff_restatement: None,
    }];

    let in_no_pref = build_panel(kt("2024-04-01T00:00:00Z"), &no_pref_fixture);
    let out_no_pref = build_panel(kt("2025-04-01T00:00:00Z"), &no_pref_fixture);
    let enc_no_pref = SixHeadEncoder::encode(&FeaturePanel::extract(&in_no_pref), &meta);
    let anchor_no_pref =
        hydrate_firm_from_panel(&in_no_pref, &firm_id, Basis::US_GAAP, shares).unwrap();
    let ex_no_pref = CausalTransitionExample::extract_from_panels(
        enc_no_pref.latent_states()[0].clone(),
        &anchor_no_pref,
        &out_no_pref,
    )
    .unwrap();
    assert!(
        !ex_no_pref.target_mask()[FreeDriverIndex::CommonDividendPayoutRatio.index()],
        "missing PreferredDividendsPaid must mask CommonDividendPayoutRatio"
    );

    let in_zero_pref = build_panel(kt("2024-04-01T00:00:00Z"), &zero_pref_fixture);
    let out_zero_pref = build_panel(kt("2025-04-01T00:00:00Z"), &zero_pref_fixture);
    let enc_zero_pref = SixHeadEncoder::encode(&FeaturePanel::extract(&in_zero_pref), &meta);
    let anchor_zero_pref =
        hydrate_firm_from_panel(&in_zero_pref, &firm_id, Basis::US_GAAP, shares).unwrap();
    let ex_zero_pref = CausalTransitionExample::extract_from_panels(
        enc_zero_pref.latent_states()[0].clone(),
        &anchor_zero_pref,
        &out_zero_pref,
    )
    .unwrap();
    assert!(
        ex_zero_pref.target_mask()[FreeDriverIndex::CommonDividendPayoutRatio.index()],
        "explicitly observed $0 PreferredDividendsPaid must mark CommonDividendPayoutRatio observed"
    );
    let paydown_idx = FreeDriverIndex::ShortTermDebtPaydownFraction.index();
    assert!(ex_zero_pref.target_mask()[paydown_idx]);
    assert!(
        (ex_zero_pref.target_drivers()[paydown_idx] - 0.60_f32).abs() < 1e-5,
        "annual ShortTermDebt ($40 -> 0.60 paydown) must not be overwritten by quarterly $100, got {}",
        ex_zero_pref.target_drivers()[paydown_idx]
    );
}

#[test]
fn walk_forward_fold_training_set_rejects_lookahead_and_duplicate_cohort_firms() {
    let fixtures = three_firm_multi_year_fixtures(false);
    let meta = peer_metadata();

    let p2023 = build_panel(kt("2023-04-01T00:00:00Z"), &fixtures);
    let p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &fixtures);
    let p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &fixtures);
    let p2026 = build_panel(kt("2026-04-01T00:00:00Z"), &fixtures);
    let p2027 = build_panel(kt("2027-04-01T00:00:00Z"), &fixtures);

    // Non-advancing outcome cutoff fails closed.
    let enc_2024 = SixHeadEncoder::encode(&FeaturePanel::extract(&p2024), &meta);
    let shares = test_shares();
    let anchor_2024 = hydrate_firm_from_panel(
        &p2024,
        enc_2024.latent_states()[0].firm(),
        Basis::US_GAAP,
        shares,
    )
    .unwrap();
    assert!(matches!(
        CausalTransitionExample::extract_from_panels(
            enc_2024.latent_states()[0].clone(),
            &anchor_2024,
            &p2024,
        )
        .unwrap_err(),
        TrainingExampleError::NonAdvancingOutcomeCutoff { .. }
    ));

    let fold =
        WalkForwardFold::try_new(kt("2024-04-01T00:00:00Z"), kt("2026-04-01T00:00:00Z"), 365)
            .unwrap();

    let train_ok = extract_cohort_examples(&p2023, &p2024, &meta);
    let train_leaking = extract_cohort_examples(&p2024, &p2025, &meta);
    let eval_ok = extract_cohort_examples(&p2026, &p2027, &meta);
    let eval_too_early = extract_cohort_examples(&p2025, &p2026, &meta);

    // Training example whose outcome cutoff exceeds fold.train_cutoff() fails closed.
    assert!(matches!(
        WalkForwardFoldTrainingSet::try_new(fold, train_leaking, eval_ok.clone()).unwrap_err(),
        WalkForwardTrainingError::TrainOutcomeExceedsCutoff { .. }
    ));

    // Evaluation example whose input cutoff precedes fold.eval_cutoff() fails closed.
    assert!(matches!(
        WalkForwardFoldTrainingSet::try_new(fold, train_ok.clone(), eval_too_early).unwrap_err(),
        WalkForwardTrainingError::EvalInputPrecedesCutoff { .. }
    ));

    // Duplicate firm in the same cohort fails closed.
    let mut dup_train = train_ok;
    dup_train.push(dup_train[0].clone());
    assert_eq!(
        WalkForwardFoldTrainingSet::try_new(fold, dup_train, eval_ok).unwrap_err(),
        WalkForwardTrainingError::DuplicateCohortFirm
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn end_to_end_walk_forward_training_convergence_causal_leakage_law_and_neural_rollout() {
    let clean_fixtures = three_firm_multi_year_fixtures(false);
    let mutated_fixtures = three_firm_multi_year_fixtures(true);
    let meta = peer_metadata();

    let build_fold_dataset = |fixtures: &[FirmFixture]| {
        let p2023 = build_panel(kt("2023-04-01T00:00:00Z"), fixtures);
        let p2024 = build_panel(kt("2024-04-01T00:00:00Z"), fixtures);
        let p2025 = build_panel(kt("2025-04-01T00:00:00Z"), fixtures);
        let p2026 = build_panel(kt("2026-04-01T00:00:00Z"), fixtures);
        let p2027 = build_panel(kt("2027-04-01T00:00:00Z"), fixtures);

        let mut train_examples = extract_cohort_examples(&p2023, &p2024, &meta);
        train_examples.extend(extract_cohort_examples(&p2024, &p2025, &meta));
        let eval_examples = extract_cohort_examples(&p2026, &p2027, &meta);

        let fold =
            WalkForwardFold::try_new(kt("2025-04-01T00:00:00Z"), kt("2026-04-01T00:00:00Z"), 365)
                .unwrap();
        let dataset =
            WalkForwardFoldTrainingSet::try_new(fold, train_examples, eval_examples).unwrap();
        (fold, dataset, p2025, p2026)
    };

    let (fold, clean_dataset, clean_p2025, clean_p2026) = build_fold_dataset(&clean_fixtures);
    let (_, mutated_dataset, mutated_p2025, _) = build_fold_dataset(&mutated_fixtures);

    let schedule = WalkForwardSchedule::try_new(vec![fold]).unwrap();
    let model_cfg = FundamentalWorldModelConfig::try_new(
        SixHeadNeuralEncoderConfig::standard(8, 12).unwrap(),
        NeuralTransitionDecoderConfig::standard(12, 16).unwrap(),
    )
    .unwrap();
    let train_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
        epochs: 25,
        learning_rate: 0.02,
        weight_decay: 1e-4,
        grad_clip_norm: Some(1.0),
        objective: TrainingObjective::GaussianNll,
        encoder_seed: 101,
        decoder_seed: 202,
    })
    .unwrap();
    let device = NdArrayDevice::Cpu;

    let clean_outcomes = WalkForwardTrainer::run_schedule::<DiffBackend>(
        &schedule,
        &model_cfg,
        &train_cfg,
        &[clean_dataset],
        &device,
    )
    .unwrap();
    let mutated_outcomes = WalkForwardTrainer::run_schedule::<DiffBackend>(
        &schedule,
        &model_cfg,
        &train_cfg,
        &[mutated_dataset],
        &device,
    )
    .unwrap();

    assert_eq!(clean_outcomes.len(), 1);
    let clean = &clean_outcomes[0];
    let mutated = &mutated_outcomes[0];

    // 1. Joint encoder + decoder optimization strictly reduces training loss
    //    and updates BOTH encoder and decoder parameters (no accidental detachment).
    assert!(clean.initial_train_loss().is_finite());
    assert!(clean.final_train_loss().is_finite());
    assert!(clean.eval_loss().is_finite());
    assert!(
        clean.final_train_loss() < clean.initial_train_loss(),
        "training loss must decrease: initial={}, final={}",
        clean.initial_train_loss(),
        clean.final_train_loss()
    );

    let init_model = model_cfg.init::<CpuBackend>(101, 202, &device);
    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let shares = test_shares();
    let clean_enc_2025 = SixHeadEncoder::encode(&FeaturePanel::extract(&clean_p2025), &meta);
    let init_batch_2025 = init_model
        .encoder()
        .encode_panel(&clean_enc_2025, &device)
        .unwrap();
    let clean_batch_2025 = clean
        .trained_model()
        .encoder()
        .encode_panel(&clean_enc_2025, &device)
        .unwrap();
    let init_z_2025: Vec<f32> = init_batch_2025.latent_z().to_data().to_vec().unwrap();
    let clean_z_2025: Vec<f32> = clean_batch_2025.latent_z().to_data().to_vec().unwrap();
    assert_ne!(
        init_z_2025, clean_z_2025,
        "encoder parameters must update during joint walk-forward training"
    );

    let anchor_2025_clean =
        hydrate_firm_from_panel(&clean_p2025, &fallen_id, Basis::US_GAAP, shares).unwrap();
    let feats_2025 = extract_state_features(
        anchor_2025_clean.state(),
        &[],
        anchor_2025_clean.latest_revenue().unwrap(),
        anchor_2025_clean.latest_operating_margin().unwrap(),
    )
    .unwrap();
    let feat_tensor = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(feats_2025.to_vec(), [1, STATE_FEATURE_DIM]),
        &device,
    );
    let init_z_fallen = init_batch_2025.firm_latent_z(&fallen_id).unwrap();
    let init_dist = init_model
        .decoder()
        .predict_distribution(init_z_fallen.clone(), feat_tensor.clone())
        .unwrap();
    let trained_dist_on_init_z = clean
        .trained_model()
        .decoder()
        .predict_distribution(init_z_fallen, feat_tensor.clone())
        .unwrap();
    let init_dec_out: Vec<f32> = init_dist.median_drivers().to_data().to_vec().unwrap();
    let trained_dec_on_init_z: Vec<f32> = trained_dist_on_init_z
        .median_drivers()
        .to_data()
        .to_vec()
        .unwrap();
    assert_ne!(
        init_dec_out, trained_dec_on_init_z,
        "decoder loc_head parameters must update during joint walk-forward training"
    );
    let init_scales: Vec<f32> = init_dist.logit_scale().to_data().to_vec().unwrap();
    let trained_scales: Vec<f32> = trained_dist_on_init_z
        .logit_scale()
        .to_data()
        .to_vec()
        .unwrap();
    assert_ne!(
        init_scales, trained_scales,
        "decoder log_scale_head parameters must update under NLL during walk-forward training"
    );

    // 2. End-to-End Training Causal Leakage Law: post-train_cutoff mutations
    //    genuinely alter the out-of-sample evaluation split (eval_loss differs),
    //    yet leave training losses, trained encoder outputs, trained decoder
    //    driver forecasts, and 2025-cutoff rollouts BIT-IDENTICAL.
    assert_ne!(
        clean.eval_loss().to_bits(),
        mutated.eval_loss().to_bits(),
        "post-train_cutoff eval mutation must measurably affect out-of-sample eval_loss"
    );
    assert_eq!(clean.initial_train_loss(), mutated.initial_train_loss());
    assert_eq!(clean.final_train_loss(), mutated.final_train_loss());

    let mutated_enc_2025 = SixHeadEncoder::encode(&FeaturePanel::extract(&mutated_p2025), &meta);
    let mutated_batch_2025 = mutated
        .trained_model()
        .encoder()
        .encode_panel(&mutated_enc_2025, &device)
        .unwrap();
    let mutated_z_2025: Vec<f32> = mutated_batch_2025.latent_z().to_data().to_vec().unwrap();
    assert_eq!(clean_z_2025, mutated_z_2025);

    let anchor_2025_mut =
        hydrate_firm_from_panel(&mutated_p2025, &fallen_id, Basis::US_GAAP, shares).unwrap();
    let clean_drivers_2025: Vec<f32> = clean
        .trained_model()
        .decoder()
        .predict_median_drivers(
            clean_batch_2025.firm_latent_z(&fallen_id).unwrap(),
            feat_tensor.clone(),
        )
        .unwrap()
        .to_data()
        .to_vec()
        .unwrap();
    let mutated_drivers_2025: Vec<f32> = mutated
        .trained_model()
        .decoder()
        .predict_median_drivers(
            mutated_batch_2025.firm_latent_z(&fallen_id).unwrap(),
            feat_tensor,
        )
        .unwrap()
        .to_data()
        .to_vec()
        .unwrap();
    assert_eq!(clean_drivers_2025, mutated_drivers_2025);

    let clean_tm_2025 = BurnTransitionModel::from_anchor_and_batch(
        clean.trained_model().decoder(),
        &clean_batch_2025,
        &anchor_2025_clean,
        0.25,
    )
    .unwrap();
    let mut_tm_2025 = BurnTransitionModel::from_anchor_and_batch(
        mutated.trained_model().decoder(),
        &mutated_batch_2025,
        &anchor_2025_mut,
        0.25,
    )
    .unwrap();
    let traj_clean_2025 = FundamentalTrajectory::rollout(
        anchor_2025_clean.cutoff(),
        anchor_2025_clean.state().clone(),
        [annual_period(2025), annual_period(2026)],
        &clean_tm_2025,
        &mut SplitMixSampler::new(9001),
    )
    .unwrap();
    let traj_mut_2025 = FundamentalTrajectory::rollout(
        anchor_2025_mut.cutoff(),
        anchor_2025_mut.state().clone(),
        [annual_period(2025), annual_period(2026)],
        &mut_tm_2025,
        &mut SplitMixSampler::new(9001),
    )
    .unwrap();
    assert_eq!(traj_clean_2025, traj_mut_2025);

    // 3. Out-of-sample neural trajectory rollout at eval_cutoff = 2026-04-01
    //    through exact double-entry AdmissiblePeriodTransition ->
    //    IntrinsicValueDistribution + ReversionHorizonDistribution.
    let eval_cutoff = fold.eval_cutoff();
    let eval_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&clean_p2026), &meta);
    let eval_batch = clean
        .trained_model()
        .encoder()
        .encode_panel(&eval_enc, &device)
        .unwrap();
    let fallen_anchor =
        hydrate_firm_from_panel(&clean_p2026, &fallen_id, Basis::US_GAAP, shares).unwrap();

    clean.trained_model().validate_compatibility().unwrap();
    let transition_model = BurnTransitionModel::from_anchor_and_batch(
        clean.trained_model().decoder(),
        &eval_batch,
        &fallen_anchor,
        0.35,
    )
    .unwrap();

    let horizon: Vec<FiscalPeriod> = (2026..=2030).map(annual_period).collect();
    let ensemble = transition_model
        .rollout_ensemble(
            eval_cutoff,
            fallen_anchor.state(),
            horizon.iter().copied(),
            16,
            50_000,
        )
        .unwrap();
    for traj in ensemble.trajectories() {
        if !traj.transitions().is_empty() {
            assert!(traj.clean_surplus().is_some());
        }
    }
    let lens = test_lens();
    let iv_dist = ensemble.intrinsic_value_distribution(lens).unwrap();
    assert_eq!(iv_dist.sample_count(), 16);
    assert!(iv_dist.minimum().amount() <= iv_dist.median().amount());
    assert!(iv_dist.median().amount() <= iv_dist.maximum().amount());

    let target = ReversionTarget::try_new(Decimal::new(10, 2), Decimal::new(25, 2)).unwrap();
    let rev_dist = ensemble.reversion_horizon_distribution(target);
    assert_eq!(
        rev_dist.reverted_count()
            + rev_dist.never_reverted_going_concern_count()
            + rev_dist.insolvent_before_reversion_count(),
        16
    );
}

#[test]
fn f64_backend_trains_and_rolls_out_without_dtype_errors() {
    let fixtures = three_firm_multi_year_fixtures(false);
    let meta = peer_metadata();
    let p2023 = build_panel(kt("2023-04-01T00:00:00Z"), &fixtures);
    let p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &fixtures);
    let p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &fixtures);
    let p2026 = build_panel(kt("2026-04-01T00:00:00Z"), &fixtures);
    let p2027 = build_panel(kt("2027-04-01T00:00:00Z"), &fixtures);

    let mut train_examples = extract_cohort_examples(&p2023, &p2024, &meta);
    train_examples.extend(extract_cohort_examples(&p2024, &p2025, &meta));
    let eval_examples = extract_cohort_examples(&p2026, &p2027, &meta);

    let fold =
        WalkForwardFold::try_new(kt("2025-04-01T00:00:00Z"), kt("2026-04-01T00:00:00Z"), 365)
            .unwrap();
    let dataset = WalkForwardFoldTrainingSet::try_new(fold, train_examples, eval_examples).unwrap();

    let model_cfg = FundamentalWorldModelConfig::try_new(
        SixHeadNeuralEncoderConfig::standard(6, 8).unwrap(),
        NeuralTransitionDecoderConfig::standard(8, 10).unwrap(),
    )
    .unwrap();
    let train_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
        epochs: 10,
        learning_rate: 0.02,
        weight_decay: 1e-4,
        grad_clip_norm: Some(1.0),
        objective: TrainingObjective::GaussianNll,
        encoder_seed: 11,
        decoder_seed: 22,
    })
    .unwrap();
    let device = NdArrayDevice::Cpu;

    let outcome = WalkForwardTrainer::train_and_evaluate_fold::<DiffBackendF64>(
        &model_cfg, &train_cfg, &dataset, &device,
    )
    .unwrap();
    assert!(outcome.initial_train_loss().is_finite());
    assert!(outcome.final_train_loss().is_finite());
    assert!(outcome.eval_loss().is_finite());
    assert!(outcome.final_train_loss() < outcome.initial_train_loss());

    let eval_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&p2026), &meta);
    let eval_batch = outcome
        .trained_model()
        .encoder()
        .encode_panel(&eval_enc, &device)
        .unwrap();
    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let anchor =
        hydrate_firm_from_panel(&p2026, &fallen_id, Basis::US_GAAP, test_shares()).unwrap();
    let tm: BurnTransitionModel<'_, CpuBackendF64> = BurnTransitionModel::from_anchor_and_batch(
        outcome.trained_model().decoder(),
        &eval_batch,
        &anchor,
        0.2,
    )
    .unwrap();
    let traj = FundamentalTrajectory::rollout(
        fold.eval_cutoff(),
        anchor.state().clone(),
        [annual_period(2026), annual_period(2027)],
        &tm,
        &mut SplitMixSampler::new(42),
    )
    .unwrap();
    assert!(matches!(
        traj.status(),
        TrajectoryStatus::GoingConcern | TrajectoryStatus::LiquidityInsolvency { .. }
    ));
}

#[test]
#[allow(clippy::too_many_lines)]
fn rollout_rejects_later_cutoff_non_annual_or_gapped_periods_profile_mismatch_and_incoherent_history()
 {
    let device = NdArrayDevice::Cpu;
    let dec = NeuralTransitionDecoderConfig::standard(8, 10)
        .unwrap()
        .init::<CpuBackend>(31, &device);
    let enc = SixHeadNeuralEncoderConfig::standard(6, 8)
        .unwrap()
        .init::<CpuBackend>(17, &device);

    let fixtures = three_firm_multi_year_fixtures(false);
    let march_cutoff = kt("2025-03-15T00:00:00Z");
    let april_cutoff = kt("2025-04-15T00:00:00Z");
    let meta = peer_metadata();
    let shares = test_shares();
    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let honored_id = FirmId::new("honored-firm").unwrap();

    let panel_a = build_panel_with_version(march_cutoff, "prof-a", &fixtures);
    let panel_b = build_panel_with_version(march_cutoff, "prof-b", &fixtures);
    let panel_out_2026 = build_panel_with_version(kt("2026-04-01T00:00:00Z"), "prof-a", &fixtures);

    let enc_a = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_a), &meta);
    let batch_a = enc.encode_panel(&enc_a, &device).unwrap();
    let anchor_a = hydrate_firm_from_panel(&panel_a, &fallen_id, Basis::US_GAAP, shares).unwrap();
    let anchor_b = hydrate_firm_from_panel(&panel_b, &fallen_id, Basis::US_GAAP, shares).unwrap();
    let honored_anchor_a =
        hydrate_firm_from_panel(&panel_a, &honored_id, Basis::US_GAAP, shares).unwrap();

    // 1. Distinct normalization profiles with identical firm/currency/cutoff fail closed.
    assert_eq!(
        BurnTransitionModel::from_anchor_and_batch(&dec, &batch_a, &anchor_b, 0.25).unwrap_err(),
        NeuralTransitionError::ProfileMismatch
    );
    let fallen_state_a = enc_a.latent_state_for(&fallen_id).unwrap().clone();
    assert_eq!(
        CausalTransitionExample::extract_from_panels(fallen_state_a, &anchor_b, &panel_out_2026)
            .unwrap_err(),
        TrainingExampleError::ProfileMismatch
    );

    // 2. Later requested trajectory cutoff (April > March) fails closed BEFORE
    //    generating any proposal on 1-period, multi-period, AND first-period-insolvency rollouts.
    let model = BurnTransitionModel::from_anchor_and_batch(&dec, &batch_a, &anchor_a, 0.2).unwrap();
    for schedule in [
        vec![annual_period(2025)],
        vec![annual_period(2025), annual_period(2026)],
    ] {
        assert_eq!(
            FundamentalTrajectory::rollout(
                april_cutoff,
                anchor_a.state().clone(),
                schedule,
                &model,
                &mut SplitMixSampler::new(5),
            )
            .unwrap_err(),
            claro::RolloutError::Model(NeuralTransitionError::CutoffMismatch {
                anchor: april_cutoff,
                batch: march_cutoff,
            })
        );
    }

    // Zero-cash fragile firm that would go insolvent on period 1 STILL fails with
    // CutoffMismatch (never reaches insolvency settlement under the wrong cutoff!).
    let fragile_y2024 = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$0",
        "$10",
        "$10",
        "$100",
        "$20",
        "$500",
        "$500",
        "$10",
        "$100",
        "$-40",
        "$10",
        "$10",
        "$50",
        "$0",
        "$-90",
        "$0",
    );
    let fragile_fixture = vec![FirmFixture {
        firm_id: "fragile-firm",
        entity_key: "ent-fragile",
        years: vec![fragile_y2024],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let fragile_panel = build_panel(march_cutoff, &fragile_fixture);
    let fragile_id = FirmId::new("fragile-firm").unwrap();
    let fragile_enc = SixHeadEncoder::encode(
        &FeaturePanel::extract(&fragile_panel),
        &CrossSectionMetadata::new(),
    );
    let fragile_batch = enc.encode_panel(&fragile_enc, &device).unwrap();
    let fragile_anchor =
        hydrate_firm_from_panel(&fragile_panel, &fragile_id, Basis::US_GAAP, shares).unwrap();
    let fragile_model =
        BurnTransitionModel::from_anchor_and_batch(&dec, &fragile_batch, &fragile_anchor, 0.0)
            .unwrap();
    assert_eq!(
        FundamentalTrajectory::rollout(
            april_cutoff,
            fragile_anchor.state().clone(),
            [annual_period(2025)],
            &fragile_model,
            &mut SplitMixSampler::new(5),
        )
        .unwrap_err(),
        claro::RolloutError::Model(NeuralTransitionError::CutoffMismatch {
            anchor: april_cutoff,
            batch: march_cutoff,
        })
    );

    // 3. Quarterly balance sheet anchor rejected by from_anchor_and_batch.
    let q_fixture = vec![FirmFixture {
        firm_id: "fallen-firm",
        entity_key: "ent-fallen",
        years: vec![fixtures[0].years[1].clone()],
        quarterly_bs: vec![QuarterlyBsSnapshot {
            period_end: date(2024, 6, 30),
            filed_at: kt("2024-08-01T00:00:00Z"),
            cash: "$650",
            st_debt: "$70",
        }],
        post_cutoff_restatement: None,
    }];
    let q_panel = build_panel(kt("2024-09-01T00:00:00Z"), &q_fixture);
    let q_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&q_panel), &meta);
    let q_batch = enc.encode_panel(&q_enc, &device).unwrap();
    let q_anchor = hydrate_firm_from_panel(&q_panel, &fallen_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        BurnTransitionModel::from_anchor_and_batch(&dec, &q_batch, &q_anchor, 0.2).unwrap_err(),
        NeuralTransitionError::MisalignedBaselineStockDate {
            stock_as_of: date(2024, 6, 30),
            baseline_period_end: date(2023, 12, 31),
        }
    );

    // 4. Non-annual (1-day & quarterly) and gapped schedules fail closed; contiguous
    //    52-week (364-day) + 53-week (371-day) annual schedules succeed.
    let one_day = FiscalPeriod::new(date(2025, 1, 1), date(2025, 1, 1), Month::JANUARY).unwrap();
    let quarterly = FiscalPeriod::new(date(2025, 1, 1), date(2025, 3, 31), Month::MARCH).unwrap();
    assert_eq!(
        FundamentalTrajectory::rollout(
            march_cutoff,
            anchor_a.state().clone(),
            [one_day],
            &model,
            &mut SplitMixSampler::new(1),
        )
        .unwrap_err(),
        claro::RolloutError::Model(NeuralTransitionError::NonAnnualPeriod { period_days: 1 })
    );
    assert_eq!(
        FundamentalTrajectory::rollout(
            march_cutoff,
            anchor_a.state().clone(),
            [quarterly],
            &model,
            &mut SplitMixSampler::new(1),
        )
        .unwrap_err(),
        claro::RolloutError::Model(NeuralTransitionError::NonAnnualPeriod { period_days: 90 })
    );
    assert_eq!(
        FundamentalTrajectory::rollout(
            march_cutoff,
            anchor_a.state().clone(),
            [annual_period(2026)],
            &model,
            &mut SplitMixSampler::new(1),
        )
        .unwrap_err(),
        claro::RolloutError::Model(NeuralTransitionError::NonContiguousPeriod {
            expected_start: date(2025, 1, 1),
            actual_start: date(2026, 1, 1),
        })
    );

    let honored_model =
        BurnTransitionModel::from_anchor_and_batch(&dec, &batch_a, &honored_anchor_a, 0.2).unwrap();
    let week_52 = FiscalPeriod::new(date(2025, 1, 1), date(2025, 12, 30), Month::DECEMBER).unwrap();
    let week_53 = FiscalPeriod::new(date(2025, 12, 31), date(2027, 1, 5), Month::JANUARY).unwrap();
    let traj_52_53 = FundamentalTrajectory::rollout(
        march_cutoff,
        honored_anchor_a.state().clone(),
        [week_52, week_53],
        &honored_model,
        &mut SplitMixSampler::new(19),
    )
    .unwrap();
    assert!(
        traj_52_53.transitions().len() == 2
            || matches!(
                traj_52_53.status(),
                TrajectoryStatus::LiquidityInsolvency { failed_period, .. }
                    if failed_period == week_53
            ),
        "both contiguous 52-week and 53-week annual periods must be admitted"
    );

    // 5. Direct propose_period rejects mismatched-firm history.
    let honored_traj = FundamentalTrajectory::rollout(
        march_cutoff,
        honored_anchor_a.state().clone(),
        [annual_period(2025)],
        &honored_model,
        &mut SplitMixSampler::new(3),
    )
    .unwrap();
    assert_eq!(
        model
            .propose_period(
                anchor_a.state(),
                honored_traj.transitions(),
                annual_period(2025),
                &mut SplitMixSampler::new(3),
            )
            .unwrap_err(),
        NeuralTransitionError::IncoherentHistory
    );
}

#[test]
fn malformed_decoder_records_fail_closed_without_panics_or_broadcasting() {
    let device = NdArrayDevice::Cpu;
    let z = Tensor::<CpuBackend, 2>::zeros([1, 8], &device);
    let s = Tensor::<CpuBackend, 2>::zeros([1, STATE_FEATURE_DIM], &device);

    // Malformed state_proj width (4 instead of STATE_FEATURE_DIM = 8).
    let base = NeuralTransitionDecoderConfig::standard(8, 10)
        .unwrap()
        .init::<CpuBackend>(41, &device);
    let mut bad_state_rec = base.clone().into_record();
    bad_state_rec.state_proj.weight =
        burn_core::module::Param::from_tensor(Tensor::<CpuBackend, 2>::zeros([4, 10], &device));
    let loaded_bad_state = base.clone().load_record(bad_state_rec);
    assert_eq!(
        loaded_bad_state
            .predict_distribution(z.clone(), s.clone())
            .unwrap_err(),
        NeuralTransitionError::InvalidModuleParameters
    );

    // Malformed 1-column loc_head (must NOT silently broadcast across 9 bounds!).
    let mut bad_head_rec = base.clone().into_record();
    bad_head_rec.loc_head.weight =
        burn_core::module::Param::from_tensor(Tensor::<CpuBackend, 2>::zeros([10, 1], &device));
    bad_head_rec.loc_head.bias = Some(burn_core::module::Param::from_tensor(
        Tensor::<CpuBackend, 1>::zeros([1], &device),
    ));
    let loaded_bad_head = base.clone().load_record(bad_head_rec);
    assert_eq!(
        loaded_bad_head
            .predict_distribution(z.clone(), s.clone())
            .unwrap_err(),
        NeuralTransitionError::InvalidModuleParameters
    );

    // Malformed log_scale_head width fails closed.
    let mut bad_scale_rec = base.clone().into_record();
    bad_scale_rec.log_scale_head.weight =
        burn_core::module::Param::from_tensor(Tensor::<CpuBackend, 2>::zeros([10, 3], &device));
    let loaded_bad_scale = base.load_record(bad_scale_rec);
    assert_eq!(
        loaded_bad_scale.predict_distribution(z, s).unwrap_err(),
        NeuralTransitionError::InvalidModuleParameters
    );
}

#[test]
fn effective_tax_rate_accounts_for_lease_charges_and_masks_missing_net_income() {
    let meta = CrossSectionMetadata::new();
    let shares = test_shares();
    let firm_id = FirmId::new("firm-tax").unwrap();

    let y2023 = full_year(
        2023,
        kt("2024-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$100",
        "$200",
        "$1200",
        "$1000",
        "$100",
        "$80",
        "$80",
        "$10",
        "$18",
        "$72",
        "$20",
    );
    // EBIT = 100, interest = 10, lease = 20 -> pre_tax = 70, tax = 14, net_income = 56.
    // Exact effective tax rate = 14 / (56 + 14) = 0.20 (NOT 14 / (100 - 10) = 0.1556).
    let mut y2024_with_lease = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$540",
        "$200",
        "$200",
        "$800",
        "$200",
        "$80",
        "$200",
        "$1240",
        "$1050",
        "$100",
        "$80",
        "$80",
        "$10",
        "$14",
        "$56",
        "$10",
    );
    y2024_with_lease.lease_charges = "$20";

    let mut y2024_no_net_income = y2024_with_lease.clone();
    y2024_no_net_income.include_net_income = false;

    let lease_fixture = vec![FirmFixture {
        firm_id: "firm-tax",
        entity_key: "ent-tax",
        years: vec![y2023.clone(), y2024_with_lease],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let no_ni_fixture = vec![FirmFixture {
        firm_id: "firm-tax",
        entity_key: "ent-tax",
        years: vec![y2023, y2024_no_net_income],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];

    let in_p = build_panel(kt("2024-04-01T00:00:00Z"), &lease_fixture);
    let out_p = build_panel(kt("2025-04-01T00:00:00Z"), &lease_fixture);
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&in_p), &meta);
    let anchor = hydrate_firm_from_panel(&in_p, &firm_id, Basis::US_GAAP, shares).unwrap();
    let ex = CausalTransitionExample::extract_from_panels(
        enc.latent_states()[0].clone(),
        &anchor,
        &out_p,
    )
    .unwrap();
    let tax_idx = FreeDriverIndex::EffectiveTaxRate.index();
    assert!(ex.target_mask()[tax_idx]);
    assert!(
        (ex.target_drivers()[tax_idx] - 0.20_f32).abs() < 1e-5,
        "effective tax rate must be 0.20 with lease charges included, got {}",
        ex.target_drivers()[tax_idx]
    );

    let in_no_ni = build_panel(kt("2024-04-01T00:00:00Z"), &no_ni_fixture);
    let out_no_ni = build_panel(kt("2025-04-01T00:00:00Z"), &no_ni_fixture);
    let enc_no_ni = SixHeadEncoder::encode(&FeaturePanel::extract(&in_no_ni), &meta);
    let anchor_no_ni =
        hydrate_firm_from_panel(&in_no_ni, &firm_id, Basis::US_GAAP, shares).unwrap();
    let ex_no_ni = CausalTransitionExample::extract_from_panels(
        enc_no_ni.latent_states()[0].clone(),
        &anchor_no_ni,
        &out_no_ni,
    )
    .unwrap();
    assert!(
        !ex_no_ni.target_mask()[tax_idx],
        "missing NetIncome must mask EffectiveTaxRate rather than falling back to incomplete pretax"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn anchor_model_rejects_substituted_opening_state_and_non_annual_or_gapped_history_and_dtype_mismatch()
 {
    let device = NdArrayDevice::Cpu;
    let dec = NeuralTransitionDecoderConfig::standard(8, 10)
        .unwrap()
        .init::<CpuBackend>(53, &device);
    let enc = SixHeadNeuralEncoderConfig::standard(6, 8)
        .unwrap()
        .init::<CpuBackend>(59, &device);

    // 1. Runtime mixed-precision tensor (FloatDType::F64 inside NdArray<f32>) fails
    //    closed with DTypeMismatch instead of panicking inside NdArray matmul.
    let z_f64_cast =
        Tensor::<CpuBackend, 2>::zeros([1, 8], &device).cast(burn_core::tensor::FloatDType::F64);
    let s_f32 = Tensor::<CpuBackend, 2>::zeros([1, STATE_FEATURE_DIM], &device);
    assert_eq!(
        dec.predict_distribution(z_f64_cast.clone(), s_f32)
            .unwrap_err(),
        NeuralTransitionError::DTypeMismatch
    );
    assert_eq!(
        BurnTransitionModel::try_new(
            &dec,
            FirmId::new("fallen-firm").unwrap(),
            kt("2025-04-01T00:00:00Z"),
            z_f64_cast,
            NonNegativeMoney::new(Decimal::from(1000), Currency::USD).unwrap(),
            Decimal::new(10, 2),
            0.0,
        )
        .unwrap_err(),
        NeuralTransitionError::DTypeMismatch
    );

    // 2. Anchor-bound FY2024 model rejects a substituted June 2024 balance sheet with
    //    identical firm, cutoff, and currency.
    let cutoff = kt("2025-04-01T00:00:00Z");
    let fixtures = three_firm_multi_year_fixtures(false);
    let panel = build_panel(cutoff, &fixtures);
    let meta = peer_metadata();
    let enc_panel = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &meta);
    let batch = enc.encode_panel(&enc_panel, &device).unwrap();
    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let anchor =
        hydrate_firm_from_panel(&panel, &fallen_id, Basis::US_GAAP, test_shares()).unwrap();
    let model = BurnTransitionModel::from_anchor_and_batch(&dec, &batch, &anchor, 0.1).unwrap();

    let usd = |amt: i64| NonNegativeMoney::new(Decimal::from(amt), Currency::USD).unwrap();
    let substituted_june_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: fallen_id.clone(),
        as_of: date(2024, 6, 30),
        known_at: cutoff,
        basis: Basis::US_GAAP,
        cash_assets: usd(680),
        receivables: usd(220),
        inventories: usd(210),
        other_current_assets: usd(0),
        net_fixed_assets: usd(820),
        intangible_assets: usd(0),
        trade_and_accrued_current_liabilities: usd(210),
        short_term_debt: usd(60),
        long_term_debt: usd(200),
        other_non_current_liabilities: usd(0),
        prior_equity_claims: usd(0),
        outstanding_shares: test_shares(),
    })
    .unwrap();
    let july_to_june = FiscalPeriod::new(date(2024, 7, 1), date(2025, 6, 30), Month::JUNE).unwrap();
    assert_eq!(
        FundamentalTrajectory::rollout(
            cutoff,
            substituted_june_state.clone(),
            [july_to_june],
            &model,
            &mut SplitMixSampler::new(7),
        )
        .unwrap_err(),
        claro::RolloutError::Model(NeuralTransitionError::OpeningStateMismatch)
    );
    assert_eq!(
        model
            .propose_period(
                &substituted_june_state,
                &[],
                july_to_june,
                &mut SplitMixSampler::new(7),
            )
            .unwrap_err(),
        NeuralTransitionError::OpeningStateMismatch
    );

    // 3. Direct propose_period rejects both quarterly and gapped historical transitions.
    let zero_proposal = PeriodFlowProposal {
        revenue: usd(100),
        cash_operating_expenses: usd(90),
        depreciation_and_amortization_ppe: usd(10),
        intangible_amortization: usd(0),
        fixed_interest_expense: usd(0),
        lease_equivalent_charges: usd(0),
        income_tax_expense: scuro::Money::zero(Currency::USD),
        non_operating_cash_items: scuro::Money::zero(Currency::USD),
        delta_receivables: scuro::Money::zero(Currency::USD),
        delta_inventories: scuro::Money::zero(Currency::USD),
        delta_other_current_assets: scuro::Money::zero(Currency::USD),
        delta_trade_and_accrued_current_liabilities: scuro::Money::zero(Currency::USD),
        delta_other_non_current_liabilities: scuro::Money::zero(Currency::USD),
        capital_expenditures: usd(10),
        ppe_disposals_book_value: usd(0),
        intangible_additions: usd(0),
        ppe_revaluations_and_impairments: scuro::Money::zero(Currency::USD),
        intangible_impairments: usd(0),
        net_short_term_debt_change: scuro::Money::zero(Currency::USD),
        net_long_term_debt_change: scuro::Money::zero(Currency::USD),
        net_prior_equity_change: scuro::Money::zero(Currency::USD),
        preferred_dividends_paid: usd(0),
        common_dividends_paid: usd(0),
        net_common_equity_issuance: scuro::Money::zero(Currency::USD),
        fx_cash_translation: scuro::Money::zero(Currency::USD),
        net_share_count_change: Decimal::ZERO,
    };

    let q1_2025 = FiscalPeriod::new(date(2025, 1, 1), date(2025, 3, 31), Month::MARCH).unwrap();
    let quarterly_hist =
        AdmissiblePeriodTransition::try_apply(anchor.state(), q1_2025, zero_proposal).unwrap();
    let next_annual_after_q1 =
        FiscalPeriod::new(date(2025, 4, 1), date(2026, 3, 31), Month::MARCH).unwrap();
    assert_eq!(
        model
            .propose_period(
                quarterly_hist.ending(),
                std::slice::from_ref(&quarterly_hist),
                next_annual_after_q1,
                &mut SplitMixSampler::new(9),
            )
            .unwrap_err(),
        NeuralTransitionError::IncoherentHistory
    );

    let gapped_hist =
        AdmissiblePeriodTransition::try_apply(anchor.state(), annual_period(2026), zero_proposal)
            .unwrap();
    assert_eq!(
        model
            .propose_period(
                gapped_hist.ending(),
                std::slice::from_ref(&gapped_hist),
                annual_period(2027),
                &mut SplitMixSampler::new(9),
            )
            .unwrap_err(),
        NeuralTransitionError::IncoherentHistory
    );
}

#[test]
fn outcome_extraction_rejects_pre_period_end_estimates_as_realized_labels() {
    let meta = CrossSectionMetadata::new();
    let shares = test_shares();
    let firm_id = FirmId::new("firm-early").unwrap();

    let y2023 = full_year(
        2023,
        kt("2024-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$100",
        "$200",
        "$1200",
        "$1000",
        "$100",
        "$80",
        "$80",
        "$15",
        "$17",
        "$68",
        "$20",
    );

    // Case A: FY2024 income statement captured in June 2024 (before 2024-12-31!)
    //         must NOT be admitted as a realized annual outcome label.
    let y2024_early_estimate = full_year(
        2024,
        kt("2024-06-15T00:00:00Z"),
        "$550",
        "$210",
        "$200",
        "$810",
        "$200",
        "$40",
        "$200",
        "$1260",
        "$1100",
        "$120",
        "$80",
        "$85",
        "$14",
        "$21",
        "$85",
        "$25",
    );
    let early_flow_fixture = vec![FirmFixture {
        firm_id: "firm-early",
        entity_key: "ent-early",
        years: vec![y2023.clone(), y2024_early_estimate.clone()],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let in_a = build_panel(kt("2024-04-01T00:00:00Z"), &early_flow_fixture);
    let out_a = build_panel(kt("2025-04-01T00:00:00Z"), &early_flow_fixture);
    let enc_a = SixHeadEncoder::encode(&FeaturePanel::extract(&in_a), &meta);
    let anchor_a = hydrate_firm_from_panel(&in_a, &firm_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        CausalTransitionExample::extract_from_panels(
            enc_a.latent_states()[0].clone(),
            &anchor_a,
            &out_a,
        )
        .unwrap_err(),
        TrainingExampleError::MissingOutcomePeriod
    );

    // Case B: Realized FY2024 income statement (Feb 2025) paired with an early
    //         June 2024 balance-sheet estimate for 2024-12-31 must mask out
    //         ShortTermDebtPaydownFraction rather than treating the estimate as realized.
    let mut y2024_early_bs = y2024_early_estimate;
    y2024_early_bs.include_is = false;
    let mut y2024_realized_is = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$550",
        "$210",
        "$200",
        "$810",
        "$200",
        "$40",
        "$200",
        "$1260",
        "$1100",
        "$120",
        "$80",
        "$85",
        "$14",
        "$21",
        "$85",
        "$25",
    );
    y2024_realized_is.include_bs = false;
    let early_bs_fixture = vec![FirmFixture {
        firm_id: "firm-early",
        entity_key: "ent-early",
        years: vec![y2023, y2024_early_bs, y2024_realized_is],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let in_b = build_panel(kt("2024-04-01T00:00:00Z"), &early_bs_fixture);
    let out_b = build_panel(kt("2025-04-01T00:00:00Z"), &early_bs_fixture);
    let enc_b = SixHeadEncoder::encode(&FeaturePanel::extract(&in_b), &meta);
    let anchor_b = hydrate_firm_from_panel(&in_b, &firm_id, Basis::US_GAAP, shares).unwrap();
    let ex_b = CausalTransitionExample::extract_from_panels(
        enc_b.latent_states()[0].clone(),
        &anchor_b,
        &out_b,
    )
    .unwrap();
    assert!(
        !ex_b.target_mask()[FreeDriverIndex::ShortTermDebtPaydownFraction.index()],
        "pre-year-end balance-sheet instant must not populate realized debt paydown target"
    );
}

struct CastToF64Mapper;

impl burn_core::module::ModuleMapper<CpuBackend> for CastToF64Mapper {
    fn map_float<const D: usize>(
        &mut self,
        param: burn_core::module::Param<Tensor<CpuBackend, D>>,
    ) -> burn_core::module::Param<Tensor<CpuBackend, D>> {
        let (id, tensor, mapper) = param.consume();
        let cast = tensor.cast(burn_core::tensor::FloatDType::F64);
        burn_core::module::Param::from_mapped_value(id, cast, mapper)
    }
}

#[test]
fn uniformly_f64_cast_decoder_on_f32_default_backend_predicts_and_rolls_out_cleanly() {
    let device = NdArrayDevice::Cpu;
    let dec_f32 = NeuralTransitionDecoderConfig::standard(8, 10)
        .unwrap()
        .init::<CpuBackend>(61, &device);
    let mut mapper = CastToF64Mapper;
    let dec_f64_cast = dec_f32.map(&mut mapper);

    let z_f64 = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(vec![0.15_f64; 8], [1, 8]),
        (&device, burn_core::tensor::DType::F64),
    );
    let s_f64 = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(vec![0.25_f64; STATE_FEATURE_DIM], [1, STATE_FEATURE_DIM]),
        (&device, burn_core::tensor::DType::F64),
    );
    let eps_f64 = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(vec![0.5_f64; FREE_DRIVER_COUNT], [1, FREE_DRIVER_COUNT]),
        (&device, burn_core::tensor::DType::F64),
    );

    let dist = dec_f64_cast
        .predict_distribution(z_f64.clone(), s_f64)
        .unwrap();
    let drivers = dist.sample_drivers(eps_f64, 1.0).unwrap();
    assert_eq!(drivers.dtype(), burn_core::tensor::DType::F64);
    let driver_vals: Vec<f64> = drivers.to_data().to_vec().unwrap();
    assert_eq!(driver_vals.len(), FREE_DRIVER_COUNT);
    for (&val, &(lo, hi)) in driver_vals.iter().zip(FREE_DRIVER_BOUNDS.iter()) {
        assert!(val.is_finite() && val >= f64::from(lo) && val <= f64::from(hi));
    }

    // Both single-path and batched rollouts construct matching F64 tensors cleanly.
    let cutoff = kt("2025-04-01T00:00:00Z");
    let fixtures = three_firm_multi_year_fixtures(false);
    let panel = build_panel(cutoff, &fixtures);
    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let anchor =
        hydrate_firm_from_panel(&panel, &fallen_id, Basis::US_GAAP, test_shares()).unwrap();
    let tm = BurnTransitionModel::try_new(
        &dec_f64_cast,
        fallen_id,
        cutoff,
        z_f64,
        anchor.latest_revenue().unwrap(),
        anchor.latest_operating_margin().unwrap(),
        0.5,
    )
    .unwrap();
    let batched = tm
        .rollout_ensemble(
            cutoff,
            anchor.state(),
            [annual_period(2025), annual_period(2026)],
            4,
            88,
        )
        .unwrap();
    let seq = TrajectoryEnsemble::rollout_many(
        cutoff,
        anchor.state(),
        [annual_period(2025), annual_period(2026)],
        &tm,
        4,
        88,
    )
    .unwrap();
    assert_eq!(batched, seq);
}

#[test]
fn walk_forward_trainer_rejects_peer_attention_until_peer_metadata_is_supplied() {
    let fixtures = three_firm_multi_year_fixtures(false);
    let meta = peer_metadata();
    let p2023 = build_panel(kt("2023-04-01T00:00:00Z"), &fixtures);
    let p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &fixtures);
    let p2026 = build_panel(kt("2026-04-01T00:00:00Z"), &fixtures);
    let p2027 = build_panel(kt("2027-04-01T00:00:00Z"), &fixtures);

    let fold =
        WalkForwardFold::try_new(kt("2024-04-01T00:00:00Z"), kt("2026-04-01T00:00:00Z"), 365)
            .unwrap();
    let dataset = WalkForwardFoldTrainingSet::try_new(
        fold,
        extract_cohort_examples(&p2023, &p2024, &meta),
        extract_cohort_examples(&p2026, &p2027, &meta),
    )
    .unwrap();

    let peer_enc_cfg = SixHeadNeuralEncoderConfig::try_new(clero::SixHeadNeuralEncoderSpec {
        head_dim: 6,
        latent_dim: 12,
        fusion_depth: 1,
        activation: clero::ActivationKind::Gelu,
        head_mask: clero::HeadMask::ALL,
        peer_attention: Some(clero::PeerAttentionConfig::try_new(3).unwrap()),
    })
    .unwrap();
    let world_cfg = FundamentalWorldModelConfig::try_new(
        peer_enc_cfg,
        NeuralTransitionDecoderConfig::standard(12, 12).unwrap(),
    )
    .unwrap();
    let train_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
        epochs: 2,
        learning_rate: 0.01,
        weight_decay: 0.0,
        grad_clip_norm: None,
        objective: TrainingObjective::GaussianNll,
        encoder_seed: 1,
        decoder_seed: 2,
    })
    .unwrap();
    let device = NdArrayDevice::Cpu;

    assert_eq!(
        WalkForwardTrainer::train_and_evaluate_fold::<DiffBackend>(
            &world_cfg, &train_cfg, &dataset, &device,
        )
        .unwrap_err(),
        WalkForwardTrainingError::UnsupportedPeerAttention
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn batched_rollout_matches_sequential_rollout_many_across_going_concern_and_insolvency_paths() {
    let device = NdArrayDevice::Cpu;
    let cutoff = kt("2025-04-01T00:00:00Z");
    let fixtures = three_firm_multi_year_fixtures(false);
    let panel = build_panel(cutoff, &fixtures);
    let meta = peer_metadata();
    let shares = test_shares();

    let enc_panel = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &meta);
    let enc = SixHeadNeuralEncoderConfig::standard(6, 8)
        .unwrap()
        .init::<CpuBackend>(17, &device);
    let batch = enc.encode_panel(&enc_panel, &device).unwrap();

    // Custom bounds + SiLU + depth 3 checkpoint round-trip.
    let mut custom_arr = FREE_DRIVER_BOUNDS;
    custom_arr[FreeDriverIndex::RevenueGrowth.index()] = (-0.35, 0.50);
    let custom_bounds = DriverBounds::try_new(custom_arr).unwrap();
    let dec_cfg = NeuralTransitionDecoderConfig::try_new(NeuralDecoderSpec {
        latent_dim: 8,
        hidden_dim: 12,
        depth: 3,
        activation: ActivationKind::Silu,
        driver_bounds: custom_bounds,
        min_logit_scale: 0.10,
        max_logit_scale: 2.0,
    })
    .unwrap();
    let dec_orig = dec_cfg.init::<CpuBackend>(23, &device);
    let dec = dec_cfg
        .init::<CpuBackend>(999, &device)
        .load_record(dec_orig.into_record());

    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let fallen_anchor =
        hydrate_firm_from_panel(&panel, &fallen_id, Basis::US_GAAP, shares).unwrap();
    let tm = BurnTransitionModel::from_anchor_and_batch(&dec, &batch, &fallen_anchor, 1.0).unwrap();
    let horizon = [
        annual_period(2025),
        annual_period(2026),
        annual_period(2027),
        annual_period(2028),
    ];

    // 1. Batched vs per-path rollout_many produces exact identical ensembles.
    let batched = tm
        .rollout_ensemble(cutoff, fallen_anchor.state(), horizon, 24, 2026)
        .unwrap();
    let sequential =
        TrajectoryEnsemble::rollout_many(cutoff, fallen_anchor.state(), horizon, &tm, 24, 2026)
            .unwrap();
    assert_eq!(batched, sequential);

    // 2. Fragile firm with debt-cliff insolvency also matches bit-for-bit across active/retired paths.
    let fragile_y2024 = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$5",
        "$20",
        "$20",
        "$100",
        "$20",
        "$400",
        "$300",
        "$10",
        "$120",
        "$-20",
        "$10",
        "$10",
        "$35",
        "$0",
        "$-55",
        "$0",
    );
    let fragile_fixture = vec![FirmFixture {
        firm_id: "fragile-batch",
        entity_key: "ent-fragile-batch",
        years: vec![fragile_y2024],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let fragile_panel = build_panel(cutoff, &fragile_fixture);
    let fragile_id = FirmId::new("fragile-batch").unwrap();
    let fragile_enc = SixHeadEncoder::encode(
        &FeaturePanel::extract(&fragile_panel),
        &CrossSectionMetadata::new(),
    );
    let fragile_batch = enc.encode_panel(&fragile_enc, &device).unwrap();
    let fragile_anchor =
        hydrate_firm_from_panel(&fragile_panel, &fragile_id, Basis::US_GAAP, shares).unwrap();
    let fragile_tm =
        BurnTransitionModel::from_anchor_and_batch(&dec, &fragile_batch, &fragile_anchor, 1.2)
            .unwrap();
    let fragile_batched = fragile_tm
        .rollout_ensemble(cutoff, fragile_anchor.state(), horizon, 16, 77)
        .unwrap();
    let fragile_seq = TrajectoryEnsemble::rollout_many(
        cutoff,
        fragile_anchor.state(),
        horizon,
        &fragile_tm,
        16,
        77,
    )
    .unwrap();
    assert_eq!(fragile_batched, fragile_seq);
    assert!(
        fragile_batched
            .trajectories()
            .iter()
            .any(|t| !t.is_going_concern()),
        "fragile debt-cliff fixture should exercise insolvency retirement in batched rollout"
    );

    // 3. Empty paths rejected; empty period schedule yields going-concern initial states.
    assert_eq!(
        tm.rollout_ensemble(cutoff, fallen_anchor.state(), horizon, 0, 1)
            .unwrap_err(),
        EnsembleRolloutError::Ensemble(InvalidTrajectoryEnsemble::Empty)
    );
    let zero_periods = tm
        .rollout_ensemble(cutoff, fallen_anchor.state(), std::iter::empty(), 3, 1)
        .unwrap();
    assert_eq!(zero_periods.trajectories().len(), 3);
    assert!(
        zero_periods
            .trajectories()
            .iter()
            .all(|t| t.transitions().is_empty() && t.is_going_concern())
    );

    // 4. Autodiff gradients flow into BOTH loc_head AND log_scale_head from reparameterized sample.
    let diff_dec = dec_cfg.init::<DiffBackend>(31, &device);
    let z_d =
        Tensor::<DiffBackend, 2>::from_data(TensorData::new(vec![0.2_f32; 8], [1, 8]), &device);
    let s_d = Tensor::<DiffBackend, 2>::from_data(
        TensorData::new(vec![0.1_f32; STATE_FEATURE_DIM], [1, STATE_FEATURE_DIM]),
        &device,
    );
    let eps_d = Tensor::<DiffBackend, 2>::from_data(
        TensorData::new(vec![0.75_f32; FREE_DRIVER_COUNT], [1, FREE_DRIVER_COUNT]),
        &device,
    );
    let dist_d = diff_dec.predict_distribution(z_d, s_d).unwrap();
    let sampled_d = dist_d.sample_drivers(eps_d, 1.0).unwrap();
    let grads = sampled_d.powf_scalar(2.0).mean().backward();
    let rec = diff_dec.into_record();
    let loc_grad: Vec<f32> = rec
        .loc_head
        .weight
        .grad(&grads)
        .expect("loc_head weight gradient must exist")
        .to_data()
        .to_vec()
        .unwrap();
    let scale_grad: Vec<f32> = rec
        .log_scale_head
        .weight
        .grad(&grads)
        .expect("log_scale_head weight gradient must exist")
        .to_data()
        .to_vec()
        .unwrap();
    assert!(loc_grad.iter().all(|g| g.is_finite()) && loc_grad.iter().any(|g| g.abs() > 0.0));
    assert!(scale_grad.iter().all(|g| g.is_finite()) && scale_grad.iter().any(|g| g.abs() > 0.0));

    // 5. SplitMixUnitSampler::for_path yields distinct unit-interval streams per path,
    //    and path i is invariant to total ensemble size.
    let mut p0 = SplitMixUnitSampler::for_path(42, 0);
    let mut p1 = SplitMixUnitSampler::for_path(42, 1);
    let u0 = p0.next_unit();
    let u1 = p1.next_unit();
    assert!((0.0..1.0).contains(&u0) && (0.0..1.0).contains(&u1) && u0 != u1);
    let ens_4 = tm
        .rollout_ensemble(cutoff, fallen_anchor.state(), horizon, 4, 2026)
        .unwrap();
    assert_eq!(ens_4.trajectories(), &batched.trajectories()[..4]);
}

#[test]
#[allow(clippy::too_many_lines)]
fn custom_bounds_preserve_widened_targets_narrow_precision_saturation_and_encoder_validation() {
    let device = NdArrayDevice::Cpu;

    // 1. Widened custom bounds: observed 120% revenue growth ($1000 -> $2200) is
    //    preserved unclamped in CausalTransitionExample and trains a widened decoder above 0.80.
    let y2023 = full_year(
        2023,
        kt("2024-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$50",
        "$150",
        "$1300",
        "$1000",
        "$150",
        "$80",
        "$80",
        "$10",
        "$28",
        "$112",
        "$20",
    );
    let y2024_boom = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$700",
        "$250",
        "$240",
        "$850",
        "$220",
        "$25",
        "$150",
        "$1645",
        "$2200",
        "$330",
        "$85",
        "$95",
        "$10",
        "$64",
        "$256",
        "$30",
    );
    let boom_fixture = vec![FirmFixture {
        firm_id: "boom-firm",
        entity_key: "ent-boom",
        years: vec![y2023, y2024_boom],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let p_in = build_panel(kt("2024-04-01T00:00:00Z"), &boom_fixture);
    let p_out = build_panel(kt("2025-04-01T00:00:00Z"), &boom_fixture);
    let meta = CrossSectionMetadata::new();
    let enc_in = SixHeadEncoder::encode(&FeaturePanel::extract(&p_in), &meta);
    let boom_id = FirmId::new("boom-firm").unwrap();
    let anchor_in =
        hydrate_firm_from_panel(&p_in, &boom_id, Basis::US_GAAP, test_shares()).unwrap();
    let ex = CausalTransitionExample::extract_from_panels(
        enc_in.latent_states()[0].clone(),
        &anchor_in,
        &p_out,
    )
    .unwrap();
    let rev_idx = FreeDriverIndex::RevenueGrowth.index();
    assert!(ex.target_mask()[rev_idx]);
    assert!(
        (ex.target_drivers()[rev_idx] - 1.20_f32).abs() < 1e-5,
        "expected unclamped 1.20 revenue growth target, got {}",
        ex.target_drivers()[rev_idx]
    );

    let mut wide_arr = FREE_DRIVER_BOUNDS;
    wide_arr[rev_idx] = (-0.50, 2.00);
    let wide_bounds = DriverBounds::try_new(wide_arr).unwrap();
    let wide_cfg = FundamentalWorldModelConfig::try_new(
        SixHeadNeuralEncoderConfig::standard(6, 8).unwrap(),
        NeuralTransitionDecoderConfig::try_new(NeuralDecoderSpec {
            latent_dim: 8,
            hidden_dim: 12,
            depth: 1,
            activation: ActivationKind::Gelu,
            driver_bounds: wide_bounds,
            min_logit_scale: 0.05,
            max_logit_scale: 2.0,
        })
        .unwrap(),
    )
    .unwrap();
    let fold = WalkForwardFold::try_new(kt("2025-04-01T00:00:00Z"), kt("2025-05-01T00:00:00Z"), 10)
        .unwrap();
    let ds = WalkForwardFoldTrainingSet::try_new(
        fold,
        vec![ex.clone()],
        vec![
            CausalTransitionExample::extract_from_panels(
                SixHeadEncoder::encode(
                    &FeaturePanel::extract(&build_panel(kt("2025-06-01T00:00:00Z"), &{
                        let mut f = boom_fixture.clone();
                        f[0].years[0].filed_at = kt("2024-02-20T00:00:00Z");
                        f[0].years[1].filed_at = kt("2025-07-01T00:00:00Z");
                        f
                    })),
                    &meta,
                )
                .latent_states()[0]
                    .clone(),
                &hydrate_firm_from_panel(
                    &build_panel(kt("2025-06-01T00:00:00Z"), &{
                        let mut f = boom_fixture.clone();
                        f[0].years[1].filed_at = kt("2025-07-01T00:00:00Z");
                        f
                    }),
                    &boom_id,
                    Basis::US_GAAP,
                    test_shares(),
                )
                .unwrap(),
                &build_panel(kt("2025-08-01T00:00:00Z"), &{
                    let mut f = boom_fixture;
                    f[0].years[1].filed_at = kt("2025-07-01T00:00:00Z");
                    f
                }),
            )
            .unwrap(),
        ],
    )
    .unwrap();
    let train_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
        epochs: 40,
        learning_rate: 0.05,
        weight_decay: 0.0,
        grad_clip_norm: Some(2.0),
        objective: TrainingObjective::GaussianNll,
        encoder_seed: 7,
        decoder_seed: 13,
    })
    .unwrap();
    let outcome = WalkForwardTrainer::train_and_evaluate_fold::<DiffBackend>(
        &wide_cfg, &train_cfg, &ds, &device,
    )
    .unwrap();
    let trained_z = outcome
        .trained_model()
        .encoder()
        .encode_panel(&enc_in, &device)
        .unwrap()
        .into_latent_z();
    let feats_t = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(ex.state_features().to_vec(), [1, STATE_FEATURE_DIM]),
        &device,
    );
    let trained_median: Vec<f32> = outcome
        .trained_model()
        .decoder()
        .predict_median_drivers(trained_z, feats_t)
        .unwrap()
        .to_data()
        .to_vec()
        .unwrap();
    assert!(
        trained_median[rev_idx] > 0.90,
        "widened decoder must learn revenue growth > 0.90 toward 1.20, got {}",
        trained_median[rev_idx]
    );

    // 2. Sub-precision collapsed bounds fail closed; representable narrow bounds stay strictly in domain.
    let mut too_narrow_rev = FREE_DRIVER_BOUNDS;
    too_narrow_rev[rev_idx] = (-0.999_999_9, -0.999_999_8);
    assert_eq!(
        DriverBounds::try_new(too_narrow_rev),
        Err(InvalidNeuralDecoderConfig::InvalidDriverBounds {
            driver: FreeDriverIndex::RevenueGrowth,
        })
    );
    let mut too_narrow_dep = FREE_DRIVER_BOUNDS;
    too_narrow_dep[FreeDriverIndex::DepreciationRateOnPpe.index()] = (0.000_000_1, 0.000_000_4);
    assert_eq!(
        DriverBounds::try_new(too_narrow_dep),
        Err(InvalidNeuralDecoderConfig::InvalidDriverBounds {
            driver: FreeDriverIndex::DepreciationRateOnPpe,
        })
    );

    let mut narrow_ok = FREE_DRIVER_BOUNDS;
    narrow_ok[rev_idx] = (-0.999_99, -0.999_96);
    narrow_ok[FreeDriverIndex::DepreciationRateOnPpe.index()] = (0.000_01, 0.000_04);
    let narrow_bounds = DriverBounds::try_new(narrow_ok).unwrap();
    let narrow_dec = NeuralTransitionDecoderConfig::try_new(NeuralDecoderSpec {
        latent_dim: 8,
        hidden_dim: 10,
        depth: 1,
        activation: ActivationKind::Gelu,
        driver_bounds: narrow_bounds,
        min_logit_scale: 0.05,
        max_logit_scale: 1.0,
    })
    .unwrap()
    .init::<CpuBackend>(3, &device);
    let big_rev = NonNegativeMoney::new(Decimal::from(10_000_000), Currency::USD).unwrap();
    let z_one = Tensor::<CpuBackend, 2>::zeros([1, 8], &device);
    let narrow_tm = BurnTransitionModel::try_new(
        &narrow_dec,
        boom_id,
        anchor_in.cutoff(),
        z_one,
        big_rev,
        Decimal::new(15, 2),
        0.5,
    )
    .unwrap();
    let narrow_batched = narrow_tm
        .rollout_ensemble(
            anchor_in.cutoff(),
            anchor_in.state(),
            [annual_period(2024)],
            4,
            9,
        )
        .unwrap();
    let narrow_seq = TrajectoryEnsemble::rollout_many(
        anchor_in.cutoff(),
        anchor_in.state(),
        [annual_period(2024)],
        &narrow_tm,
        4,
        9,
    )
    .unwrap();
    assert_eq!(narrow_batched, narrow_seq);
    for traj in narrow_batched.trajectories() {
        let step = &traj.transitions()[0];
        assert!(
            step.proposal().revenue.amount() > Decimal::ZERO,
            "narrow rev_growth (-0.99999, -0.99996) must stay strictly > -1.0 (revenue > 0)"
        );
    }

    // 3. Saturated sigmoid respects exact upper/lower endpoints on asymmetric f32 and f64 bounds.
    let mut asym_arr = FREE_DRIVER_BOUNDS;
    asym_arr[rev_idx] = (-0.5_f32, 0.1_f32);
    let asym_bounds = DriverBounds::try_new(asym_arr).unwrap();
    let asym_dec = NeuralTransitionDecoderConfig::try_new(NeuralDecoderSpec {
        latent_dim: 8,
        hidden_dim: 10,
        depth: 1,
        activation: ActivationKind::Gelu,
        driver_bounds: asym_bounds,
        min_logit_scale: 0.05,
        max_logit_scale: 0.3,
    })
    .unwrap()
    .init::<CpuBackend>(5, &device);
    let mut sat_rec = asym_dec.clone().into_record();
    sat_rec.loc_head.bias = Some(burn_core::module::Param::from_tensor(
        Tensor::<CpuBackend, 1>::from_data(
            TensorData::new(vec![100.0_f32; FREE_DRIVER_COUNT], [FREE_DRIVER_COUNT]),
            &device,
        ),
    ));
    sat_rec.log_scale_head.bias = Some(burn_core::module::Param::from_tensor(Tensor::<
        CpuBackend,
        1,
    >::from_data(
        TensorData::new(vec![100.0_f32; FREE_DRIVER_COUNT], [FREE_DRIVER_COUNT]),
        &device,
    )));
    let sat_dec = asym_dec.load_record(sat_rec);
    let z8 = Tensor::<CpuBackend, 2>::zeros([1, 8], &device);
    let s8 = Tensor::<CpuBackend, 2>::zeros([1, STATE_FEATURE_DIM], &device);
    let sat_dist = sat_dec
        .predict_distribution(z8.clone(), s8.clone())
        .unwrap();
    let sat_med: Vec<f32> = sat_dist.median_drivers().to_data().to_vec().unwrap();
    assert!(
        sat_med[rev_idx] <= 0.1_f32,
        "saturated asymmetric upper bound must not exceed 0.1_f32, got {:.10}",
        sat_med[rev_idx]
    );
    let sat_scales: Vec<f32> = sat_dist.logit_scale().to_data().to_vec().unwrap();
    assert!(
        sat_scales
            .iter()
            .all(|sc| (0.05_f32..=0.3_f32).contains(sc))
    );

    let mut f64_mapper = CastToF64Mapper;
    let sat_dec_f64 = sat_dec.map(&mut f64_mapper);
    let sat_dist_f64 = sat_dec_f64
        .predict_distribution(
            z8.cast(burn_core::tensor::FloatDType::F64),
            s8.cast(burn_core::tensor::FloatDType::F64),
        )
        .unwrap();
    let sat_scales_f64: Vec<f64> = sat_dist_f64.logit_scale().to_data().to_vec().unwrap();
    assert!(
        sat_scales_f64
            .iter()
            .all(|sc| (f64::from(0.05_f32)..=f64::from(0.3_f32)).contains(sc))
    );

    // 4. SixHeadNeuralEncoder::try_load_record and NeuralTransitionDecoder::try_load_record
    //    fail closed without panicking on malformed shapes, depth/peer mismatches,
    //    missing required biases/LayerNorm betas, or unexpected state_proj bias.
    let wm = wide_cfg.init::<CpuBackend>(1, 2, &device);
    let mut bad_enc_rec = wm.encoder().clone().into_record();
    bad_enc_rec.fusion_in.weight =
        burn_core::module::Param::from_tensor(Tensor::<CpuBackend, 2>::zeros([4, 8], &device));
    assert_eq!(
        wm.encoder()
            .clone()
            .try_load_record(bad_enc_rec)
            .unwrap_err(),
        clero::NeuralEncodeError::InvalidModuleParameters
    );
    let mut missing_enc_bias = wm.encoder().clone().into_record();
    missing_enc_bias.fusion_in.bias = None;
    assert_eq!(
        wm.encoder()
            .clone()
            .try_load_record(missing_enc_bias)
            .unwrap_err(),
        clero::NeuralEncodeError::InvalidModuleParameters
    );
    let mut missing_enc_beta = wm.encoder().clone().into_record();
    missing_enc_beta.fusion_norm_out.beta = None;
    assert_eq!(
        wm.encoder()
            .clone()
            .try_load_record(missing_enc_beta)
            .unwrap_err(),
        clero::NeuralEncodeError::InvalidModuleParameters
    );

    let mut bad_dec_rec = wm.decoder().clone().into_record();
    bad_dec_rec.latent_proj.weight =
        burn_core::module::Param::from_tensor(Tensor::<CpuBackend, 2>::zeros([2, 8], &device));
    assert_eq!(
        wm.decoder()
            .clone()
            .try_load_record(bad_dec_rec)
            .unwrap_err(),
        NeuralTransitionError::InvalidModuleParameters
    );
    let mut missing_loc_bias = wm.decoder().clone().into_record();
    missing_loc_bias.loc_head.bias = None;
    assert_eq!(
        wm.decoder()
            .clone()
            .try_load_record(missing_loc_bias)
            .unwrap_err(),
        NeuralTransitionError::InvalidModuleParameters
    );
    let mut missing_norm_beta = wm.decoder().clone().into_record();
    missing_norm_beta.out_norm.beta = None;
    assert_eq!(
        wm.decoder()
            .clone()
            .try_load_record(missing_norm_beta)
            .unwrap_err(),
        NeuralTransitionError::InvalidModuleParameters
    );
    let mut unexpected_state_bias = wm.decoder().clone().into_record();
    unexpected_state_bias.state_proj.bias =
        Some(burn_core::module::Param::from_tensor(
            Tensor::<CpuBackend, 1>::zeros([wm.decoder().hidden_dim()], &device),
        ));
    assert_eq!(
        wm.decoder()
            .clone()
            .try_load_record(unexpected_state_bias)
            .unwrap_err(),
        NeuralTransitionError::InvalidModuleParameters
    );
    // Valid decoder record (keeping intentionally bias-free state_proj) loads cleanly.
    let valid_dec_rec = wm.decoder().clone().into_record();
    assert!(wm.decoder().clone().try_load_record(valid_dec_rec).is_ok());
    // Uniformly f64-cast encoder and decoder records on NdArray<f32> are rejected
    // by try_load_record because they disagree with the receiving module's f32 dtype.
    let mut f64_mapper = CastToF64Mapper;
    let enc_f64_rec = wm.encoder().clone().map(&mut f64_mapper).into_record();
    assert_eq!(
        wm.encoder()
            .clone()
            .try_load_record(enc_f64_rec)
            .unwrap_err(),
        clero::NeuralEncodeError::InvalidModuleParameters
    );
    let dec_f64_rec = wm.decoder().clone().map(&mut f64_mapper).into_record();
    assert_eq!(
        wm.decoder()
            .clone()
            .try_load_record(dec_f64_rec)
            .unwrap_err(),
        NeuralTransitionError::InvalidModuleParameters
    );

    // TrainingObjective rejects unknown fields on every variant (including unit variants).
    assert!(serde_json::from_str::<TrainingObjective>(r#"{"kind":"gaussian_nll"}"#).is_ok());
    assert!(serde_json::from_str::<TrainingObjective>(r#"{"kind":"mse"}"#).is_ok());
    assert!(serde_json::from_str::<TrainingObjective>(r#"{"kind":"huber","delta":0.5}"#).is_ok());
    assert!(serde_json::from_str::<TrainingObjective>(r#"{"kind":"mse","delta":0.25}"#).is_err());
    assert!(
        serde_json::from_str::<TrainingObjective>(r#"{"kind":"gaussian_nll","delta":0.25}"#)
            .is_err()
    );
    assert!(
        serde_json::from_str::<TrainingObjective>(r#"{"kind":"huber","delta":0.5,"extra":1}"#)
            .is_err()
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn multi_step_sequences_objectives_peer_attention_training_diagnostics_and_firm_report() {
    let device = NdArrayDevice::Cpu;
    let clean_fixtures = three_firm_multi_year_fixtures(false);
    let mutated_fixtures = three_firm_multi_year_fixtures(true);
    let shares = test_shares();

    // Build cutoff-evidenced PeerGroupIds for peer-attention training + causal leakage test.
    let filed_2020 = kt("2020-01-01T00:00:00Z");
    let post_train_cutoff = kt("2025-09-01T00:00:00Z");
    let grp_retail = PeerGroupId::try_new("sic:5331").unwrap();
    let grp_rail = PeerGroupId::try_new("sic:4011").unwrap();
    let mut peer_meta_clean = CrossSectionMetadata::new();
    for (firm, grp) in [
        ("fallen-firm", &grp_retail),
        ("honored-firm", &grp_retail),
        ("fragile-firm", &grp_rail),
    ] {
        peer_meta_clean
            .insert(
                FirmId::new(firm).unwrap(),
                PeerHomogeneityRevision::try_new(
                    filed_2020,
                    "cls:v1",
                    PeerHomogeneity::Homogeneous,
                )
                .unwrap()
                .with_peer_group(grp.clone()),
            )
            .unwrap();
    }
    let mut peer_meta_post_reclass = peer_meta_clean.clone();
    peer_meta_post_reclass
        .insert(
            FirmId::new("fallen-firm").unwrap(),
            PeerHomogeneityRevision::try_new(
                post_train_cutoff,
                "cls:v2-reclass",
                PeerHomogeneity::Homogeneous,
            )
            .unwrap()
            .with_peer_group(grp_rail),
        )
        .unwrap();

    let p2023 = build_panel(kt("2023-04-01T00:00:00Z"), &clean_fixtures);
    let p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &clean_fixtures);
    let p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &clean_fixtures);
    let p2026 = build_panel(kt("2026-04-01T00:00:00Z"), &clean_fixtures);
    let p2027 = build_panel(kt("2027-04-01T00:00:00Z"), &clean_fixtures);

    // 1. Multi-step (K = 2) causal sequence extraction: p2023 -> [p2024, p2025]
    let enc_2023 = SixHeadEncoder::encode(&FeaturePanel::extract(&p2023), &peer_meta_clean);
    let mut train_sequences = Vec::new();
    for state in enc_2023.latent_states() {
        let anchor = hydrate_firm_from_panel(&p2023, state.firm(), Basis::US_GAAP, shares).unwrap();
        let seq = CausalTransitionExample::extract_sequence_from_panels(
            state.clone(),
            &anchor,
            &[&p2024, &p2025],
        )
        .unwrap();
        assert_eq!(seq.horizon(), 2);
        // Step 0 has trailing_growth = 0.0; Step 1 has genuine non-zero realized FY2024 growth!
        assert_eq!(seq.steps()[0].state_features()[7], 0.0);
        assert!(
            seq.steps()[1].state_features()[7].abs() > 0.01,
            "step 1 must carry genuine realized trailing_revenue_growth, got {}",
            seq.steps()[1].state_features()[7]
        );
        train_sequences.push(seq);
    }

    // Sequence horizon bounds fail closed.
    let first_state = enc_2023.latent_states()[0].clone();
    let first_anchor =
        hydrate_firm_from_panel(&p2023, first_state.firm(), Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        CausalTransitionExample::extract_sequence_from_panels(first_state, &first_anchor, &[])
            .unwrap_err(),
        TrainingExampleError::InvalidSequenceHorizon {
            max: MAX_SEQUENCE_HORIZON,
        }
    );

    // Intermediate missing balance sheet fails closed with IncompleteIntermediateState.
    let mut incomplete_fixtures = clean_fixtures.clone();
    incomplete_fixtures[0].years[1].include_bs = false;
    let inc_p2023 = build_panel(kt("2023-04-01T00:00:00Z"), &incomplete_fixtures);
    let inc_p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &incomplete_fixtures);
    let inc_p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &incomplete_fixtures);
    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let inc_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&inc_p2023), &peer_meta_clean);
    let inc_anchor =
        hydrate_firm_from_panel(&inc_p2023, &fallen_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        CausalTransitionExample::extract_sequence_from_panels(
            inc_enc.latent_state_for(&fallen_id).unwrap().clone(),
            &inc_anchor,
            &[&inc_p2024, &inc_p2025],
        )
        .unwrap_err(),
        TrainingExampleError::IncompleteIntermediateState
    );

    // Fold rejects a 2-step training sequence when step 1 exceeds fold.train_cutoff() even though step 0 does not.
    let eval_examples = extract_cohort_examples(&p2026, &p2027, &peer_meta_clean);
    let too_early_fold =
        WalkForwardFold::try_new(kt("2024-04-01T00:00:00Z"), kt("2026-04-01T00:00:00Z"), 365)
            .unwrap();
    assert!(matches!(
        WalkForwardFoldTrainingSet::try_new(
            too_early_fold,
            train_sequences.clone(),
            eval_examples.clone(),
        )
        .unwrap_err(),
        WalkForwardTrainingError::TrainOutcomeExceedsCutoff { .. }
    ));

    // 2. Peer-attention joint training on 2-step sequences under GaussianNll:
    //    - updates encoder peer_attention weights, decoder loc_head, decoder log_scale_head,
    //      AND decoder state_proj row 7 (trailing_revenue_growth)!
    //    - post-train_cutoff peer reclassification leaves trained model weights & train loss bit-identical!
    let fold =
        WalkForwardFold::try_new(kt("2025-04-01T00:00:00Z"), kt("2026-04-01T00:00:00Z"), 365)
            .unwrap();
    let dataset =
        WalkForwardFoldTrainingSet::try_new(fold, train_sequences, eval_examples).unwrap();

    let world_cfg = FundamentalWorldModelConfig::try_new(
        SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
            head_dim: 6,
            latent_dim: 12,
            fusion_depth: 1,
            activation: ActivationKind::Silu,
            head_mask: clero::HeadMask::ALL,
            peer_attention: Some(PeerAttentionConfig::try_new(3).unwrap()),
        })
        .unwrap(),
        NeuralTransitionDecoderConfig::standard(12, 16).unwrap(),
    )
    .unwrap();

    let nll_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
        epochs: 20,
        learning_rate: 0.02,
        weight_decay: 0.0,
        grad_clip_norm: Some(1.0),
        objective: TrainingObjective::GaussianNll,
        encoder_seed: 31,
        decoder_seed: 47,
    })
    .unwrap();

    let init_dec_rec = world_cfg
        .init::<CpuBackend>(31, 47, &device)
        .decoder()
        .clone()
        .into_record();
    let enc_2026_clean = SixHeadEncoder::encode(&FeaturePanel::extract(&p2026), &peer_meta_clean);
    let mut peer_ctx_clean = PeerCohortContext::new(peer_meta_clean.clone());
    peer_ctx_clean.insert_normalized_panel(&p2023).unwrap();
    peer_ctx_clean.insert_normalized_panel(&p2026).unwrap();

    let mut peer_ctx_reclass = PeerCohortContext::new(peer_meta_post_reclass.clone());
    peer_ctx_reclass.insert_normalized_panel(&p2023).unwrap();
    peer_ctx_reclass.insert_normalized_panel(&p2026).unwrap();

    // Missing cohort in PeerCohortContext fails closed with MissingPeerCohort.
    let empty_ctx = PeerCohortContext::new(peer_meta_clean.clone());
    assert!(matches!(
        WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
            &world_cfg,
            &nll_cfg,
            &dataset,
            Some(&empty_ctx),
            &device,
        )
        .unwrap_err(),
        WalkForwardTrainingError::MissingPeerCohort { .. }
    ));

    // Mismatched metadata (example encoded with empty CrossSectionMetadata vs PeerCohortContext)
    // and label-filtered sub-panel states fail closed with PeerCohortStateMismatch.
    let wrong_meta_eval = extract_cohort_examples(&p2026, &p2027, &CrossSectionMetadata::new());
    let wrong_meta_ds = WalkForwardFoldTrainingSet::try_new(
        fold,
        dataset.train_examples().to_vec(),
        wrong_meta_eval,
    )
    .unwrap();
    assert_eq!(
        WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
            &world_cfg,
            &nll_cfg,
            &wrong_meta_ds,
            Some(&peer_ctx_clean),
            &device,
        )
        .unwrap_err(),
        WalkForwardTrainingError::PeerCohortStateMismatch
    );
    let filtered_panel_2026 = build_panel(kt("2026-04-01T00:00:00Z"), &clean_fixtures[..1]);
    let filtered_eval = extract_cohort_examples(&filtered_panel_2026, &p2027, &peer_meta_clean);
    let filtered_ds =
        WalkForwardFoldTrainingSet::try_new(fold, dataset.train_examples().to_vec(), filtered_eval)
            .unwrap();
    assert!(matches!(
        WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
            &world_cfg,
            &nll_cfg,
            &filtered_ds,
            Some(&peer_ctx_clean),
            &device,
        )
        .unwrap_err(),
        WalkForwardTrainingError::MissingPeerCohort { .. }
            | WalkForwardTrainingError::PeerCohortStateMismatch
    ));

    // Multi-cohort gradient accumulation (two training cutoffs p2023 + p2024 in one fold)
    // converges cleanly with O(1 cohort) autodiff memory.
    let mut multi_cohort_train = extract_cohort_examples(&p2023, &p2024, &peer_meta_clean);
    multi_cohort_train.extend(extract_cohort_examples(&p2024, &p2025, &peer_meta_clean));
    let multi_cohort_ds = WalkForwardFoldTrainingSet::try_new(
        fold,
        multi_cohort_train,
        dataset.eval_examples().to_vec(),
    )
    .unwrap();
    let mut peer_ctx_multi = peer_ctx_clean.clone();
    peer_ctx_multi.insert_normalized_panel(&p2024).unwrap();
    let multi_out = WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
        &world_cfg,
        &nll_cfg,
        &multi_cohort_ds,
        Some(&peer_ctx_multi),
        &device,
    )
    .unwrap();
    assert!(multi_out.final_train_loss() < multi_out.initial_train_loss());

    let outcome_clean = WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
        &world_cfg,
        &nll_cfg,
        &dataset,
        Some(&peer_ctx_clean),
        &device,
    )
    .unwrap();
    let outcome_reclass = WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
        &world_cfg,
        &nll_cfg,
        &dataset,
        Some(&peer_ctx_reclass),
        &device,
    )
    .unwrap();

    assert_eq!(outcome_clean.epoch_train_losses().len(), 20);
    assert_eq!(
        outcome_clean.initial_train_loss(),
        outcome_clean.epoch_train_losses()[0]
    );
    assert!(
        outcome_clean.final_train_loss() < outcome_clean.initial_train_loss(),
        "NLL training loss must decrease: {} -> {}",
        outcome_clean.initial_train_loss(),
        outcome_clean.final_train_loss()
    );
    // Peer-metadata causal leakage law: post-train_cutoff reclassification leaves training bit-identical,
    // while genuinely affecting post-reclassification eval_cutoff (2026-04-01) loss!
    assert_eq!(
        outcome_clean.epoch_train_losses(),
        outcome_reclass.epoch_train_losses()
    );
    assert_eq!(
        outcome_clean.final_train_loss(),
        outcome_reclass.final_train_loss()
    );
    assert_ne!(
        outcome_clean.eval_loss().to_bits(),
        outcome_reclass.eval_loss().to_bits()
    );

    struct FloatParamCollector(Vec<Vec<f32>>);
    impl burn_core::module::ModuleVisitor<CpuBackend> for FloatParamCollector {
        fn visit_float<const D: usize>(
            &mut self,
            param: &burn_core::module::Param<Tensor<CpuBackend, D>>,
        ) {
            self.0.push(param.val().to_data().to_vec().unwrap());
        }
    }

    let init_world = world_cfg.init::<CpuBackend>(31, 47, &device);
    let mut init_enc_params = FloatParamCollector(Vec::new());
    let mut trained_enc_params = FloatParamCollector(Vec::new());
    init_world.encoder().visit(&mut init_enc_params);
    outcome_clean
        .trained_model()
        .encoder()
        .visit(&mut trained_enc_params);
    assert_eq!(init_enc_params.0.len(), trained_enc_params.0.len());
    // PeerSelfAttentionBlock sits at the end of SixHeadNeuralEncoder (norm + q/k/v/o proj = 10 params).
    let tail_start = init_enc_params.0.len() - 10;
    let peer_params_changed = init_enc_params.0[tail_start..]
        .iter()
        .zip(trained_enc_params.0[tail_start..].iter())
        .filter(|(a, b)| a != b)
        .count();
    assert!(
        peer_params_changed >= 8,
        "peer attention projections must update during joint training (changed {peer_params_changed}/10 params)"
    );

    let trained_dec_rec = outcome_clean
        .trained_model()
        .decoder()
        .clone()
        .into_record();

    let init_loc: Vec<f32> = init_dec_rec
        .loc_head
        .weight
        .val()
        .to_data()
        .to_vec()
        .unwrap();
    let trained_loc: Vec<f32> = trained_dec_rec
        .loc_head
        .weight
        .val()
        .to_data()
        .to_vec()
        .unwrap();
    assert_ne!(
        init_loc, trained_loc,
        "loc_head weight must update under NLL"
    );

    let init_scale_w: Vec<f32> = init_dec_rec
        .log_scale_head
        .weight
        .val()
        .to_data()
        .to_vec()
        .unwrap();
    let trained_scale_w: Vec<f32> = trained_dec_rec
        .log_scale_head
        .weight
        .val()
        .to_data()
        .to_vec()
        .unwrap();
    assert_ne!(
        init_scale_w, trained_scale_w,
        "log_scale_head weight must update directly under GaussianNll"
    );

    let init_state_w: Vec<f32> = init_dec_rec
        .state_proj
        .weight
        .val()
        .to_data()
        .to_vec()
        .unwrap();
    let trained_state_w: Vec<f32> = trained_dec_rec
        .state_proj
        .weight
        .val()
        .to_data()
        .to_vec()
        .unwrap();
    // Row 7 (trailing_revenue_growth) occupies indices [7*16 .. 8*16].
    assert_ne!(
        &init_state_w[7 * 16..8 * 16],
        &trained_state_w[7 * 16..8 * 16],
        "multi-step sequences must update state_proj row 7 (trailing_revenue_growth)"
    );

    // 3. Out-of-sample EvaluationDiagnostics invariants.
    let diag = outcome_clean.eval_diagnostics();
    assert!(diag.total_observed_drivers() > 0);
    assert!(diag.mean_rmse().is_finite() && diag.mean_rmse() >= 0.0);
    assert!(diag.mean_mae().is_finite() && diag.mean_mae() >= 0.0);
    assert!(diag.mean_clipped_nll().is_finite());
    assert!((0.0..=1.0).contains(&diag.coverage_80()));
    assert!((0.0..=1.0).contains(&diag.coverage_90()));
    assert!(diag.coverage_80() <= diag.coverage_90());
    let sum_per_driver: usize = diag
        .per_driver()
        .iter()
        .flatten()
        .map(|d| d.observed_count())
        .sum();
    assert_eq!(sum_per_driver, diag.total_observed_drivers());
    assert!(diag.driver(FreeDriverIndex::RevenueGrowth).is_some());

    // 4. Huber (including large delta = 1e8 without f32 cancellation) and Mse objectives
    //    converge and update loc_head while leaving log_scale_head untouched.
    let mut huber_large_loc = None;
    let mut huber_unit_loc = None;
    for obj in [
        TrainingObjective::Huber { delta: 0.2 },
        TrainingObjective::Huber { delta: 1.0 },
        TrainingObjective::Huber { delta: 1e8 },
        TrainingObjective::Mse,
    ] {
        let obj_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
            epochs: 15,
            learning_rate: 0.02,
            weight_decay: 0.0,
            grad_clip_norm: Some(1.0),
            objective: obj,
            encoder_seed: 31,
            decoder_seed: 47,
        })
        .unwrap();
        let out = WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
            &world_cfg,
            &obj_cfg,
            &dataset,
            Some(&peer_ctx_clean),
            &device,
        )
        .unwrap();
        assert!(out.final_train_loss() < out.initial_train_loss());
        let dec_rec = out.trained_model().decoder().clone().into_record();
        let loc_w: Vec<f32> = dec_rec.loc_head.weight.val().to_data().to_vec().unwrap();
        let scale_w: Vec<f32> = dec_rec
            .log_scale_head
            .weight
            .val()
            .to_data()
            .to_vec()
            .unwrap();
        assert_ne!(init_loc, loc_w);
        assert_eq!(init_scale_w, scale_w);
        if obj == (TrainingObjective::Huber { delta: 1.0 }) {
            huber_unit_loc = Some(loc_w);
        } else if obj == (TrainingObjective::Huber { delta: 1e8 }) {
            huber_large_loc = Some(loc_w);
        }
    }
    assert_eq!(
        huber_unit_loc, huber_large_loc,
        "Huber(delta=1e8) must match exact quadratic Huber(delta=1.0) without f32 cancellation"
    );

    // 5. Ergonomic FundamentalWorldModel::evaluate_firm_panel & WalkForwardFoldOutcome::evaluate_firm_panel
    //    enforce training-cutoff and fold-eval-cutoff causality plus post-cutoff restatement invariance.
    assert_eq!(
        outcome_clean.trained_model().trained_through(),
        Some(fold.train_cutoff())
    );
    let horizon_2023 = [annual_period(2023)];
    let horizon = [
        annual_period(2025),
        annual_period(2026),
        annual_period(2027),
    ];
    let horizon_2026 = [
        annual_period(2026),
        annual_period(2027),
        annual_period(2028),
    ];
    let target = ReversionTarget::try_new(Decimal::new(10, 2), Decimal::new(25, 2)).unwrap();
    let lens = test_lens();
    let mutated_p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &mutated_fixtures);

    // Historical panel (2023 < train_cutoff 2025) fails closed on trained_model.evaluate_firm_panel.
    assert_eq!(
        outcome_clean
            .trained_model()
            .evaluate_firm_panel(
                &FirmEvaluationRequest {
                    panel: &p2023,
                    cross_section_metadata: &peer_meta_clean,
                    firm: &fallen_id,
                    basis: Basis::US_GAAP,
                    outstanding_shares: shares,
                    periods: &horizon_2023,
                    num_paths: 4,
                    base_seed: 777,
                    temperature: 0.75,
                    valuation_lens: lens,
                    reversion_target: target,
                },
                &device,
            )
            .unwrap_err(),
        FirmEvaluationError::PanelPrecedesModelTrainingCutoff {
            trained_through: fold.train_cutoff(),
            panel_cutoff: p2023.as_of(),
        }
    );

    // Purge-gap panel (2025 < eval_cutoff 2026) fails closed on WalkForwardFoldOutcome::evaluate_firm_panel.
    assert_eq!(
        outcome_clean
            .evaluate_firm_panel(
                &FirmEvaluationRequest {
                    panel: &p2025,
                    cross_section_metadata: &peer_meta_clean,
                    firm: &fallen_id,
                    basis: Basis::US_GAAP,
                    outstanding_shares: shares,
                    periods: &horizon,
                    num_paths: 4,
                    base_seed: 777,
                    temperature: 0.75,
                    valuation_lens: lens,
                    reversion_target: target,
                },
                &device,
            )
            .unwrap_err(),
        FirmEvaluationError::PanelPrecedesFoldEvalCutoff {
            eval_cutoff: fold.eval_cutoff(),
            panel_cutoff: p2025.as_of(),
        }
    );

    // Purged evaluation cutoff (2026 >= eval_cutoff) succeeds on WalkForwardFoldOutcome::evaluate_firm_panel.
    let eval_req_2026 = FirmEvaluationRequest {
        panel: &p2026,
        cross_section_metadata: &peer_meta_clean,
        firm: &fallen_id,
        basis: Basis::US_GAAP,
        outstanding_shares: shares,
        periods: &horizon_2026,
        num_paths: 8,
        base_seed: 777,
        temperature: 0.75,
        valuation_lens: lens,
        reversion_target: target,
    };
    let eval_report = outcome_clean
        .evaluate_firm_panel(&eval_req_2026, &device)
        .unwrap();
    assert_eq!(eval_report.ensemble().trajectories().len(), 8);
    assert_eq!(eval_report.valuation_lens(), lens);
    assert_eq!(eval_report.reversion_target(), target);
    assert_eq!(eval_report.temperature(), 0.75);
    assert_eq!(eval_report.base_seed(), 777);

    // Atomic, integrity-bound, serde-persistable WorldModelCheckpoint survives
    // JSON round-trip across process boundaries, preserves trained_through
    // provenance, restores bit-identically onto CpuBackend (f32) and cleanly
    // onto CpuBackendF64 (f64), and rejects cross-fold substitution, cutoff
    // tampering, config drift, and malformed weights without panicking.
    let ckpt = outcome_clean.trained_model().to_checkpoint().unwrap();
    assert_eq!(ckpt.trained_through(), Some(fold.train_cutoff()));
    assert!(ckpt.weights_byte_len() > 0);
    let ckpt_json = serde_json::to_string(&ckpt).unwrap();
    let ckpt_roundtrip = WorldModelCheckpoint::from_bounded_reader(
        std::io::Cursor::new(ckpt_json.as_bytes()),
        ckpt_json.len(),
        |bytes| serde_json::from_slice(bytes),
    )
    .unwrap();
    assert_eq!(ckpt_roundtrip, ckpt);
    assert_eq!(ckpt_roundtrip.integrity_sha256(), ckpt.integrity_sha256());

    let restored = ckpt_roundtrip.restore::<CpuBackend>(&device).unwrap();
    assert_eq!(restored.trained_through(), Some(fold.train_cutoff()));
    assert_eq!(
        restored
            .evaluate_firm_panel(&eval_req_2026, &device)
            .unwrap(),
        eval_report
    );
    assert_eq!(
        restored
            .evaluate_firm_panel(
                &FirmEvaluationRequest {
                    panel: &p2023,
                    cross_section_metadata: &peer_meta_clean,
                    firm: &fallen_id,
                    basis: Basis::US_GAAP,
                    outstanding_shares: shares,
                    periods: &horizon_2023,
                    num_paths: 4,
                    base_seed: 777,
                    temperature: 0.75,
                    valuation_lens: lens,
                    reversion_target: target,
                },
                &device,
            )
            .unwrap_err(),
        FirmEvaluationError::PanelPrecedesModelTrainingCutoff {
            trained_through: fold.train_cutoff(),
            panel_cutoff: p2023.as_of(),
        }
    );

    // Double-precision f64 restoration works cleanly from the same checkpoint.
    let restored_f64 = ckpt_roundtrip.restore::<CpuBackendF64>(&device).unwrap();
    let f64_report = restored_f64
        .evaluate_firm_panel(&eval_req_2026, &device)
        .unwrap();
    assert_eq!(f64_report.ensemble().trajectories().len(), 8);

    // Untrained initialized model fails closed with MissingTrainingCutoff
    // (and FundamentalWorldModel does not expose Burn Module::load_record).
    let untrained = world_cfg.init::<CpuBackend>(0, 0, &device);
    assert_eq!(
        untrained
            .evaluate_firm_panel(&eval_req_2026, &device)
            .unwrap_err(),
        FirmEvaluationError::MissingTrainingCutoff
    );

    // Cross-fold weight substitution and independent cutoff/config tampering
    // fail closed at Deserialize because config, trained_through, and
    // weights_blob are bound together by integrity_sha256.
    let ckpt_val: serde_json::Value = serde_json::from_str(&ckpt_json).unwrap();

    // 1. Substituting another trained model's same-architecture weights while
    //    retaining the earlier checkpoint's trained_through fails closed.
    let alt_ckpt = multi_out.trained_model().to_checkpoint().unwrap();
    let alt_val: serde_json::Value =
        serde_json::from_str(&serde_json::to_string(&alt_ckpt).unwrap()).unwrap();
    let mut swapped_weights = ckpt_val.clone();
    swapped_weights["weights_blob"] = alt_val["weights_blob"].clone();
    assert!(serde_json::from_value::<WorldModelCheckpoint>(swapped_weights).is_err());

    // 2. Assigning a valid trained_through cutoff to an untrained checkpoint
    //    cannot bypass MissingTrainingCutoff.
    let untrained_ckpt = untrained.to_checkpoint().unwrap();
    let mut forged_untrained: serde_json::Value =
        serde_json::from_str(&serde_json::to_string(&untrained_ckpt).unwrap()).unwrap();
    forged_untrained["trained_through"] = ckpt_val["trained_through"].clone();
    assert!(serde_json::from_value::<WorldModelCheckpoint>(forged_untrained).is_err());

    // 3. Modifying trained_through independently on a trained checkpoint fails closed.
    let mut backdated_cutoff = ckpt_val.clone();
    backdated_cutoff["trained_through"] = serde_json::json!("2020-01-01T00:00:00Z");
    assert!(serde_json::from_value::<WorldModelCheckpoint>(backdated_cutoff).is_err());

    // 4. Empty weights, corrupted bytes, and mismatched config fields fail closed.
    let mut empty_w = ckpt_val.clone();
    empty_w["weights_blob"] = serde_json::json!([]);
    assert!(serde_json::from_value::<WorldModelCheckpoint>(empty_w).is_err());

    let mut corrupt_w = ckpt_val.clone();
    corrupt_w["weights_blob"] = serde_json::json!([0xde, 0xad, 0xbe, 0xef]);
    assert!(serde_json::from_value::<WorldModelCheckpoint>(corrupt_w).is_err());

    let mut wrong_enc_depth = ckpt_val.clone();
    wrong_enc_depth["config"]["encoder"]["fusion_depth"] = serde_json::json!(2);
    assert!(serde_json::from_value::<WorldModelCheckpoint>(wrong_enc_depth).is_err());

    let mut wrong_peer_attn = ckpt_val.clone();
    wrong_peer_attn["config"]["encoder"]["peer_attention"] = serde_json::Value::Null;
    assert!(serde_json::from_value::<WorldModelCheckpoint>(wrong_peer_attn).is_err());

    // Toggling isolate_by_archetype on a serialized checkpoint without
    // recomputing its integrity digest must be rejected.
    let mut toggled_peer_iso = ckpt_val.clone();
    toggled_peer_iso["config"]["encoder"]["peer_attention"]["isolate_by_archetype"] =
        serde_json::json!(true);
    assert!(serde_json::from_value::<WorldModelCheckpoint>(toggled_peer_iso).is_err());

    let mut wrong_dec_depth = ckpt_val;
    wrong_dec_depth["config"]["decoder"]["depth"] = serde_json::json!(3);
    assert!(serde_json::from_value::<WorldModelCheckpoint>(wrong_dec_depth).is_err());

    // Trust-boundary demonstration: registering the same 1-firm filtered panel in BOTH
    // PeerCohortContext and supervised extraction alters peer-attended evaluation vs full panel.
    let mut filtered_ctx = PeerCohortContext::new(peer_meta_clean.clone());
    filtered_ctx.insert_normalized_panel(&p2023).unwrap();
    filtered_ctx
        .insert_normalized_panel(&filtered_panel_2026)
        .unwrap();
    let filtered_outcome = WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
        &world_cfg,
        &nll_cfg,
        &filtered_ds,
        Some(&filtered_ctx),
        &device,
    )
    .unwrap();
    let full_1firm_eval: Vec<CausalTransitionExample> = dataset
        .eval_examples()
        .iter()
        .filter(|ex| ex.input_state().firm() == &fallen_id)
        .cloned()
        .collect();
    let full_1firm_ds = WalkForwardFoldTrainingSet::try_new(
        fold,
        dataset.train_examples().to_vec(),
        full_1firm_eval,
    )
    .unwrap();
    let full_1firm_outcome = WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
        &world_cfg,
        &nll_cfg,
        &full_1firm_ds,
        Some(&peer_ctx_clean),
        &device,
    )
    .unwrap();
    assert_ne!(
        filtered_outcome.eval_loss().to_bits(),
        full_1firm_outcome.eval_loss().to_bits(),
        "omitting live peers from the registered NormalizedPanel alters peer-attended evaluation"
    );

    // Multi-step (horizon == 2) evaluation diagnostics aggregate observed drivers across both steps.
    let enc_2025 = SixHeadEncoder::encode(&FeaturePanel::extract(&p2025), &peer_meta_clean);
    let anchor_2025 = hydrate_firm_from_panel(&p2025, &fallen_id, Basis::US_GAAP, shares).unwrap();
    let eval_seq_2step = CausalTransitionExample::extract_sequence_from_panels(
        enc_2025.latent_state_for(&fallen_id).unwrap().clone(),
        &anchor_2025,
        &[&p2026, &p2027],
    )
    .unwrap();
    assert_eq!(eval_seq_2step.horizon(), 2);
    let fold_2024_2025 =
        WalkForwardFold::try_new(kt("2024-04-01T00:00:00Z"), kt("2025-04-01T00:00:00Z"), 365)
            .unwrap();
    let train_1step = extract_cohort_examples(&p2023, &p2024, &peer_meta_clean);
    let multi_eval_ds =
        WalkForwardFoldTrainingSet::try_new(fold_2024_2025, train_1step, vec![eval_seq_2step])
            .unwrap();
    let std_cfg = FundamentalWorldModelConfig::try_new(
        SixHeadNeuralEncoderConfig::standard(6, 8).unwrap(),
        NeuralTransitionDecoderConfig::standard(8, 12).unwrap(),
    )
    .unwrap();
    let multi_eval_out = WalkForwardTrainer::train_and_evaluate_fold::<DiffBackend>(
        &std_cfg,
        &nll_cfg,
        &multi_eval_ds,
        &device,
    )
    .unwrap();
    let multi_rev_diag = multi_eval_out
        .eval_diagnostics()
        .driver(FreeDriverIndex::RevenueGrowth)
        .unwrap();
    assert_eq!(multi_rev_diag.observed_count(), 2);

    // Structured TrainingExampleError::InputCutoffMismatch retains state & anchor cutoffs.
    let anchor_2024_fallen =
        hydrate_firm_from_panel(&p2024, &fallen_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        CausalTransitionExample::extract_from_panels(
            enc_2023.latent_state_for(&fallen_id).unwrap().clone(),
            &anchor_2024_fallen,
            &p2025,
        )
        .unwrap_err(),
        TrainingExampleError::InputCutoffMismatch {
            state_cutoff: p2023.as_of(),
            anchor_cutoff: p2024.as_of(),
        }
    );

    let report_clean = outcome_clean
        .trained_model()
        .evaluate_firm_panel(
            &FirmEvaluationRequest {
                panel: &p2025,
                cross_section_metadata: &peer_meta_clean,
                firm: &fallen_id,
                basis: Basis::US_GAAP,
                outstanding_shares: shares,
                periods: &horizon,
                num_paths: 12,
                base_seed: 777,
                temperature: 0.75,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        )
        .unwrap();
    let report_mutated = outcome_clean
        .trained_model()
        .evaluate_firm_panel(
            &FirmEvaluationRequest {
                panel: &mutated_p2025,
                cross_section_metadata: &peer_meta_post_reclass,
                firm: &fallen_id,
                basis: Basis::US_GAAP,
                outstanding_shares: shares,
                periods: &horizon,
                num_paths: 12,
                base_seed: 777,
                temperature: 0.75,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        )
        .unwrap();

    assert_eq!(report_clean, report_mutated);
    assert_eq!(report_clean.ensemble().trajectories().len(), 12);
    assert_eq!(report_clean.intrinsic_value().sample_count(), 12);
    assert_eq!(report_clean.reversion_horizon().sample_count(), 12);
    assert!(
        report_clean
            .head_gates()
            .iter()
            .all(|g| g.is_finite() && *g >= 0.0)
    );
    assert!(report_clean.head_gates().iter().sum::<f64>() > 0.99);

    // 6. Survivorship-safe peer attention invariance: removing a peer's future
    //    outcome labels (e.g., honored-firm delists before FY2026) while keeping
    //    the full cutoff-selected PeerCohortContext leaves fallen-firm's fixed-model
    //    evaluation prediction and diagnostics exact bit-for-bit vs live full-panel inference!
    let fallen_eval_only: Vec<CausalTransitionExample> = dataset
        .eval_examples()
        .iter()
        .filter(|ex| ex.input_state().firm() == &fallen_id)
        .cloned()
        .collect();
    assert_eq!(fallen_eval_only.len(), 1);
    let fallen_only_ds = WalkForwardFoldTrainingSet::try_new(
        fold,
        dataset.train_examples().to_vec(),
        fallen_eval_only.clone(),
    )
    .unwrap();
    let outcome_delisted_peer =
        WalkForwardTrainer::train_and_evaluate_fold_with_peers::<DiffBackend>(
            &world_cfg,
            &nll_cfg,
            &fallen_only_ds,
            Some(&peer_ctx_clean),
            &device,
        )
        .unwrap();
    // Compute exact fixed-model prediction for fallen-firm on the FULL 3-firm p2026 panel.
    let full_batch_2026 = outcome_clean
        .trained_model()
        .encoder()
        .encode_panel_with_peers(&enc_2026_clean, &peer_meta_clean, &device)
        .unwrap();
    let z_fallen_full = full_batch_2026.firm_latent_z(&fallen_id).unwrap();
    let s_fallen_2026 = Tensor::<CpuBackend, 2>::from_data(
        TensorData::new(
            fallen_eval_only[0].state_features().to_vec(),
            [1, STATE_FEATURE_DIM],
        ),
        &device,
    );
    let direct_med: Vec<f32> = outcome_clean
        .trained_model()
        .decoder()
        .predict_median_drivers(z_fallen_full, s_fallen_2026)
        .unwrap()
        .to_data()
        .to_vec()
        .unwrap();
    let rev_idx = FreeDriverIndex::RevenueGrowth.index();
    let expected_rev_err = (f64::from(direct_med[rev_idx])
        - f64::from(fallen_eval_only[0].target_drivers()[rev_idx]))
    .abs();
    let delisted_rev_diag = outcome_delisted_peer
        .eval_diagnostics()
        .driver(FreeDriverIndex::RevenueGrowth)
        .unwrap();
    assert!(
        (delisted_rev_diag.mae() - expected_rev_err).abs() < 1e-12,
        "delisting a peer's future labels must NOT alter fallen-firm's peer-attended prediction: diag={} vs direct={}",
        delisted_rev_diag.mae(),
        expected_rev_err
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn out_of_support_diagnostics_use_raw_targets_and_extraction_enforces_margin_domain() {
    let device = NdArrayDevice::Cpu;
    let shares = test_shares();
    let meta = CrossSectionMetadata::new();

    // 1. Out-of-support realized observation: RevenueGrowth = 1.20 vs standard
    //    decoder ceiling 0.80 must report raw MAE/RMSE >= 0.40, coverage = 0.0,
    //    and out_of_support_count = 1.
    let y2023 = full_year(
        2023,
        kt("2024-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$50",
        "$150",
        "$1300",
        "$1000",
        "$150",
        "$80",
        "$80",
        "$10",
        "$28",
        "$112",
        "$20",
    );
    let y2024_normal = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$550",
        "$210",
        "$205",
        "$810",
        "$205",
        "$40",
        "$150",
        "$1380",
        "$1100",
        "$165",
        "$80",
        "$82",
        "$10",
        "$31",
        "$124",
        "$25",
    );
    let y2025_boom = full_year(
        2025,
        kt("2026-02-20T00:00:00Z"),
        "$750",
        "$260",
        "$250",
        "$860",
        "$230",
        "$20",
        "$150",
        "$1720",
        "$2420",
        "$363",
        "$85",
        "$95",
        "$10",
        "$70",
        "$283",
        "$35",
    );
    let boom_fixture = vec![FirmFixture {
        firm_id: "oos-firm",
        entity_key: "ent-oos",
        years: vec![y2023, y2024_normal, y2025_boom],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let oos_id = FirmId::new("oos-firm").unwrap();
    let p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &boom_fixture);
    let p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &boom_fixture);
    let p2026 = build_panel(kt("2026-04-01T00:00:00Z"), &boom_fixture);

    let enc_2024 = SixHeadEncoder::encode(&FeaturePanel::extract(&p2024), &meta);
    let enc_2025 = SixHeadEncoder::encode(&FeaturePanel::extract(&p2025), &meta);
    let anchor_2024 = hydrate_firm_from_panel(&p2024, &oos_id, Basis::US_GAAP, shares).unwrap();
    let anchor_2025 = hydrate_firm_from_panel(&p2025, &oos_id, Basis::US_GAAP, shares).unwrap();

    let eval_ex = CausalTransitionExample::extract_from_panels(
        enc_2025.latent_states()[0].clone(),
        &anchor_2025,
        &p2026,
    )
    .unwrap();
    // FY2025 revenue $2420 vs FY2024 $1100 -> raw growth = 1.20 (outside standard upper bound 0.80).
    let rev_idx = FreeDriverIndex::RevenueGrowth.index();
    assert!((eval_ex.target_drivers()[rev_idx] - 1.20_f32).abs() < 1e-5);

    let valid_fold =
        WalkForwardFold::try_new(kt("2025-03-01T00:00:00Z"), kt("2025-04-01T00:00:00Z"), 10)
            .unwrap();
    // Use March 2025 cutoff for train outcome so fold purge gap holds cleanly.
    let p2025_mar = build_panel(kt("2025-03-01T00:00:00Z"), &boom_fixture);
    let train_ex_mar = CausalTransitionExample::extract_from_panels(
        enc_2024.latent_states()[0].clone(),
        &anchor_2024,
        &p2025_mar,
    )
    .unwrap();
    let ds =
        WalkForwardFoldTrainingSet::try_new(valid_fold, vec![train_ex_mar], vec![eval_ex]).unwrap();
    let std_world_cfg = FundamentalWorldModelConfig::try_new(
        SixHeadNeuralEncoderConfig::standard(6, 8).unwrap(),
        NeuralTransitionDecoderConfig::standard(8, 12).unwrap(),
    )
    .unwrap();
    let train_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
        epochs: 5,
        learning_rate: 0.01,
        weight_decay: 0.0,
        grad_clip_norm: Some(1.0),
        objective: TrainingObjective::GaussianNll,
        encoder_seed: 3,
        decoder_seed: 5,
    })
    .unwrap();
    let outcome = WalkForwardTrainer::train_and_evaluate_fold::<DiffBackend>(
        &std_world_cfg,
        &train_cfg,
        &ds,
        &device,
    )
    .unwrap();
    let rev_diag = outcome
        .eval_diagnostics()
        .driver(FreeDriverIndex::RevenueGrowth)
        .unwrap();
    assert_eq!(rev_diag.observed_count(), 1);
    assert_eq!(rev_diag.out_of_support_count(), 1);
    assert_eq!(rev_diag.coverage_80(), 0.0);
    assert_eq!(rev_diag.coverage_90(), 0.0);
    // Predicted median <= 0.80 while raw target is 1.20 -> true MAE and RMSE >= 0.40!
    assert!(
        rev_diag.mae() >= 0.40 - 1e-5,
        "out-of-support MAE must reflect raw 1.20 vs <=0.80 (>=0.40), got {}",
        rev_diag.mae()
    );
    assert!(
        rev_diag.rmse() >= 0.40 - 1e-5,
        "out-of-support RMSE must reflect raw 1.20 vs <=0.80 (>=0.40), got {}",
        rev_diag.rmse()
    );
    assert!(outcome.eval_diagnostics().out_of_support_count() >= 1);

    // 2. Operating margin outside [-5, 1] fails closed in BOTH single-step and multi-step extraction.
    let y2023_extreme = full_year(
        2023,
        kt("2024-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$50",
        "$150",
        "$1300",
        "$100",
        "$-600",
        "$80",
        "$80",
        "$10",
        "$0",
        "$-610",
        "$0",
    );
    let y2024_ok = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$50",
        "$150",
        "$1300",
        "$1000",
        "$100",
        "$80",
        "$80",
        "$10",
        "$18",
        "$72",
        "$10",
    );
    let extreme_step0_fixture = vec![FirmFixture {
        firm_id: "extreme-m",
        entity_key: "ent-ext",
        years: vec![y2023_extreme, y2024_ok],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let ext_id = FirmId::new("extreme-m").unwrap();
    let ext_p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &extreme_step0_fixture);
    let ext_p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &extreme_step0_fixture);
    let ext_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&ext_p2024), &meta);
    let ext_anchor = hydrate_firm_from_panel(&ext_p2024, &ext_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        CausalTransitionExample::extract_from_panels(
            ext_enc.latent_states()[0].clone(),
            &ext_anchor,
            &ext_p2025,
        )
        .unwrap_err(),
        TrainingExampleError::InvalidInitialOperatingMargin
    );

    // Step 1 intermediate extreme margin (-6.0 in FY2024 feeding FY2025) also fails closed.
    let y2023_ok = full_year(
        2023,
        kt("2024-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$50",
        "$150",
        "$1300",
        "$1000",
        "$100",
        "$80",
        "$80",
        "$10",
        "$18",
        "$72",
        "$10",
    );
    let y2024_extreme = full_year(
        2024,
        kt("2025-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$50",
        "$150",
        "$1300",
        "$100",
        "$-600",
        "$80",
        "$80",
        "$10",
        "$0",
        "$-610",
        "$0",
    );
    let y2025_ok = full_year(
        2025,
        kt("2026-02-20T00:00:00Z"),
        "$500",
        "$200",
        "$200",
        "$800",
        "$200",
        "$50",
        "$150",
        "$1300",
        "$1000",
        "$100",
        "$80",
        "$80",
        "$10",
        "$18",
        "$72",
        "$10",
    );
    let extreme_step1_fixture = vec![FirmFixture {
        firm_id: "extreme-m",
        entity_key: "ent-ext",
        years: vec![y2023_ok, y2024_extreme, y2025_ok],
        quarterly_bs: Vec::new(),
        post_cutoff_restatement: None,
    }];
    let s1_p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &extreme_step1_fixture);
    let s1_p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &extreme_step1_fixture);
    let s1_p2026 = build_panel(kt("2026-04-01T00:00:00Z"), &extreme_step1_fixture);
    let s1_enc = SixHeadEncoder::encode(&FeaturePanel::extract(&s1_p2024), &meta);
    let s1_anchor = hydrate_firm_from_panel(&s1_p2024, &ext_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(
        CausalTransitionExample::extract_sequence_from_panels(
            s1_enc.latent_states()[0].clone(),
            &s1_anchor,
            &[&s1_p2025, &s1_p2026],
        )
        .unwrap_err(),
        TrainingExampleError::InvalidInitialOperatingMargin
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn panel_evaluation_survivorship_audit_and_insolvency_brier_calibration() {
    let device = NdArrayDevice::Cpu;
    let fixtures = three_firm_multi_year_fixtures(false);
    let shares = test_shares();

    let p2023 = build_panel(kt("2023-04-01T00:00:00Z"), &fixtures);
    let p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &fixtures);
    let p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &fixtures);
    let p2026 = build_panel(kt("2026-04-01T00:00:00Z"), &fixtures);
    let p2027 = build_panel(kt("2027-04-01T00:00:00Z"), &fixtures);

    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let honored_id = FirmId::new("honored-firm").unwrap();
    let stressed_id = FirmId::new("steady-firm").unwrap();
    let meta = CrossSectionMetadata::new();

    let fold =
        WalkForwardFold::try_new(kt("2025-04-01T00:00:00Z"), kt("2026-04-01T00:00:00Z"), 365)
            .unwrap();
    let train_ex = extract_cohort_examples(&p2023, &p2024, &meta);
    let eval_ex = extract_cohort_examples(&p2026, &p2027, &meta);
    let dataset = WalkForwardFoldTrainingSet::try_new(fold, train_ex, eval_ex).unwrap();

    let enc_cfg = SixHeadNeuralEncoderConfig::standard(6, 8).unwrap();
    let dec_cfg = NeuralTransitionDecoderConfig::standard(8, 12).unwrap();
    let world_cfg = FundamentalWorldModelConfig::try_new(enc_cfg, dec_cfg).unwrap();
    let train_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
        epochs: 8,
        learning_rate: 0.02,
        weight_decay: 0.0,
        grad_clip_norm: Some(1.0),
        objective: TrainingObjective::GaussianNll,
        encoder_seed: 13,
        decoder_seed: 19,
    })
    .unwrap();
    let outcome = WalkForwardTrainer::train_and_evaluate_fold::<DiffBackend>(
        &world_cfg, &train_cfg, &dataset, &device,
    )
    .unwrap();

    let ev = LifecycleEvidence::try_new("sec-edgar:registry").unwrap();
    let active_2020 = FirmLifecycleState::Active {
        effective_date: CivilDate::new(2020, Month::JANUARY, 1).unwrap(),
    };
    let active_only_revs = vec![
        FirmLifecycleRevision::new(
            fallen_id.clone(),
            kt("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
        FirmLifecycleRevision::new(
            honored_id.clone(),
            kt("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
        FirmLifecycleRevision::new(
            stressed_id.clone(),
            kt("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
    ];
    let reg_pre_events = FirmLifecycleRegistry::try_new(active_only_revs.clone()).unwrap();

    // Post-eval-cutoff realized events during 2026..=2028 horizon:
    // - stressed_id files Chapter 7 liquidation on 2027-08-15 (distress exit -> y = 1)
    // - honored_id is acquired in a cash buyout on 2027-11-01 (non-distress exit -> right-censored)
    // - fallen_id remains active through 2028-12-31 (survived -> y = 0)
    let mut post_event_revs = active_only_revs;
    post_event_revs.push(FirmLifecycleRevision::new(
        stressed_id.clone(),
        kt("2027-08-16T00:00:00Z"),
        FirmLifecycleState::Delisted {
            effective_date: CivilDate::new(2027, Month::AUGUST, 15).unwrap(),
            reason: DelistingReason::BankruptcyLiquidation,
            terminal_recovery_per_share: None,
        },
        ev.clone(),
    ));
    post_event_revs.push(FirmLifecycleRevision::new(
        honored_id.clone(),
        kt("2027-11-02T00:00:00Z"),
        FirmLifecycleState::Delisted {
            effective_date: CivilDate::new(2027, Month::NOVEMBER, 1).unwrap(),
            reason: DelistingReason::MergerAcquisition,
            terminal_recovery_per_share: None,
        },
        ev.clone(),
    ));
    let reg_with_outcomes = FirmLifecycleRegistry::try_new(post_event_revs).unwrap();

    let horizon = [
        annual_period(2026),
        annual_period(2027),
        annual_period(2028),
    ];
    let target = ReversionTarget::try_new(Decimal::new(10, 2), Decimal::new(25, 2)).unwrap();
    let lens = test_lens();

    let specs_abc = [
        PanelFirmSpec {
            firm: &fallen_id,
            basis: Basis::US_GAAP,
            outstanding_shares: shares,
        },
        PanelFirmSpec {
            firm: &honored_id,
            basis: Basis::US_GAAP,
            outstanding_shares: shares,
        },
        PanelFirmSpec {
            firm: &stressed_id,
            basis: Basis::US_GAAP,
            outstanding_shares: shares,
        },
    ];
    let specs_cba = [specs_abc[2], specs_abc[1], specs_abc[0]];

    let report_abc = outcome
        .evaluate_panel(
            &PanelEvaluationRequest {
                panel: &p2026,
                cross_section_metadata: &meta,
                lifecycle_registry: Some(&reg_pre_events),
                firms: &specs_abc,
                periods: &horizon,
                num_paths: 8,
                base_seed: 2026,
                temperature: 0.5,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        )
        .unwrap();

    // Order-independence AND post-cutoff lifecycle causality law:
    // reversing input order and adding 2027 delistings leaves the 2026 report bit-identical!
    let report_cba_future_reg = outcome
        .evaluate_panel(
            &PanelEvaluationRequest {
                panel: &p2026,
                cross_section_metadata: &meta,
                lifecycle_registry: Some(&reg_with_outcomes),
                firms: &specs_cba,
                periods: &horizon,
                num_paths: 8,
                base_seed: 2026,
                temperature: 0.5,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        )
        .unwrap();
    assert_eq!(report_abc, report_cba_future_reg);
    assert_eq!(report_abc.firm_reports().len(), 3);
    assert!(
        report_abc
            .survivorship_audit()
            .unwrap()
            .is_complete_and_clean()
    );
    assert!(report_abc.report_for(&fallen_id).is_some());
    assert!(report_abc.report_for(&honored_id).is_some());
    assert!(report_abc.report_for(&stressed_id).is_some());
    assert!((0.0..=1.0).contains(&report_abc.mean_insolvency_probability()));

    // Fail-closed guards: purge-gap cutoff, empty firms, duplicates, empty horizon, already delisted.
    assert!(matches!(
        outcome.evaluate_panel(
            &PanelEvaluationRequest {
                panel: &p2025,
                cross_section_metadata: &meta,
                lifecycle_registry: None,
                firms: &specs_abc,
                periods: &horizon,
                num_paths: 4,
                base_seed: 1,
                temperature: 0.5,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        ),
        Err(FirmEvaluationError::PanelPrecedesFoldEvalCutoff { .. })
    ));
    assert_eq!(
        outcome
            .evaluate_panel(
                &PanelEvaluationRequest {
                    panel: &p2026,
                    cross_section_metadata: &meta,
                    lifecycle_registry: None,
                    firms: &[],
                    periods: &horizon,
                    num_paths: 4,
                    base_seed: 1,
                    temperature: 0.5,
                    valuation_lens: lens,
                    reversion_target: target,
                },
                &device,
            )
            .unwrap_err(),
        FirmEvaluationError::EmptyFirmList
    );
    assert!(matches!(
        outcome.evaluate_panel(
            &PanelEvaluationRequest {
                panel: &p2026,
                cross_section_metadata: &meta,
                lifecycle_registry: None,
                firms: &[specs_abc[0], specs_abc[0]],
                periods: &horizon,
                num_paths: 4,
                base_seed: 1,
                temperature: 0.5,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        ),
        Err(FirmEvaluationError::DuplicateFirm { .. })
    ));
    assert_eq!(
        outcome
            .evaluate_panel(
                &PanelEvaluationRequest {
                    panel: &p2026,
                    cross_section_metadata: &meta,
                    lifecycle_registry: None,
                    firms: &specs_abc,
                    periods: &[],
                    num_paths: 4,
                    base_seed: 1,
                    temperature: 0.5,
                    valuation_lens: lens,
                    reversion_target: target,
                },
                &device,
            )
            .unwrap_err(),
        FirmEvaluationError::EmptyHorizon
    );
    let already_delisted_reg = FirmLifecycleRegistry::try_new([FirmLifecycleRevision::new(
        stressed_id.clone(),
        kt("2025-12-01T00:00:00Z"),
        FirmLifecycleState::Delisted {
            effective_date: CivilDate::new(2025, Month::NOVEMBER, 15).unwrap(),
            reason: DelistingReason::DistressedDelisting,
            terminal_recovery_per_share: None,
        },
        ev.clone(),
    )])
    .unwrap();
    assert!(matches!(
        outcome.evaluate_panel(
            &PanelEvaluationRequest {
                panel: &p2026,
                cross_section_metadata: &meta,
                lifecycle_registry: Some(&already_delisted_reg),
                firms: &specs_abc,
                periods: &horizon,
                num_paths: 4,
                base_seed: 1,
                temperature: 0.5,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        ),
        Err(FirmEvaluationError::FirmAlreadyDelisted {
            reason: DelistingReason::DistressedDelisting,
            ..
        })
    ));

    // Realized insolvency calibration:
    // Compile-time check that reversion_horizon() returns by value (Copy).
    let _: claro::ReversionHorizonDistribution = report_abc
        .report_for(&fallen_id)
        .unwrap()
        .reversion_horizon();

    // Aggregate panel path and transition budgets reject oversized products before rollout.
    assert_eq!(
        outcome
            .evaluate_panel(
                &PanelEvaluationRequest {
                    panel: &p2026,
                    cross_section_metadata: &meta,
                    lifecycle_registry: None,
                    firms: &specs_abc,
                    periods: &horizon,
                    num_paths: usize::MAX,
                    base_seed: 1,
                    temperature: 0.5,
                    valuation_lens: lens,
                    reversion_target: target,
                },
                &device,
            )
            .unwrap_err(),
        FirmEvaluationError::PanelPathBudgetExceeded {
            limit: MAX_PANEL_EVALUATION_PATHS,
        }
    );
    assert_eq!(
        outcome
            .evaluate_panel(
                &PanelEvaluationRequest {
                    panel: &p2026,
                    cross_section_metadata: &meta,
                    lifecycle_registry: None,
                    firms: &specs_abc,
                    periods: &horizon,
                    num_paths: (MAX_PANEL_EVALUATION_PATHS / 3) + 1,
                    base_seed: 1,
                    temperature: 0.5,
                    valuation_lens: lens,
                    reversion_target: target,
                },
                &device,
            )
            .unwrap_err(),
        FirmEvaluationError::PanelPathBudgetExceeded {
            limit: MAX_PANEL_EVALUATION_PATHS,
        }
    );
    let long_horizon: Vec<FiscalPeriod> = (2026..2046).map(annual_period).collect();
    assert_eq!(
        outcome
            .evaluate_panel(
                &PanelEvaluationRequest {
                    panel: &p2026,
                    cross_section_metadata: &meta,
                    lifecycle_registry: None,
                    firms: &specs_abc,
                    periods: &long_horizon,
                    num_paths: 5_000,
                    base_seed: 1,
                    temperature: 0.5,
                    valuation_lens: lens,
                    reversion_target: target,
                },
                &device,
            )
            .unwrap_err(),
        FirmEvaluationError::PanelTransitionBudgetExceeded {
            limit: MAX_PANEL_EVALUATION_TRANSITIONS,
        }
    );

    // Missing lifecycle coverage (empty or partial registry) fails closed instead of
    // silently treating unregistered firms as confirmed survivals.
    let empty_reg = FirmLifecycleRegistry::try_new([]).unwrap();
    assert!(matches!(
        report_abc.calibrate_insolvency_outcomes(&empty_reg, kt("2029-03-01T00:00:00Z")),
        Err(InsolvencyCalibrationError::MissingLifecycleCoverage { .. })
    ));
    let partial_reg = FirmLifecycleRegistry::try_new([FirmLifecycleRevision::new(
        fallen_id.clone(),
        kt("2020-01-02T00:00:00Z"),
        active_2020,
        ev.clone(),
    )])
    .unwrap();
    assert!(matches!(
        report_abc.calibrate_insolvency_outcomes(&partial_reg, kt("2029-03-01T00:00:00Z")),
        Err(InsolvencyCalibrationError::MissingLifecycleCoverage { .. })
    ));

    // Pre-cutoff bankruptcy (Feb 2026) followed by pre-cutoff reactivation (Mar 2026)
    // must NOT be misclassified as a post-cutoff (after 2026-04-01) horizon distress event.
    let reactivated_revs = vec![
        FirmLifecycleRevision::new(
            fallen_id.clone(),
            kt("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
        FirmLifecycleRevision::new(
            fallen_id.clone(),
            kt("2026-02-16T00:00:00Z"),
            FirmLifecycleState::Delisted {
                effective_date: CivilDate::new(2026, Month::FEBRUARY, 15).unwrap(),
                reason: DelistingReason::BankruptcyReorganization,
                terminal_recovery_per_share: None,
            },
            ev.clone(),
        ),
        FirmLifecycleRevision::new(
            fallen_id.clone(),
            kt("2026-03-16T00:00:00Z"),
            FirmLifecycleState::Active {
                effective_date: CivilDate::new(2026, Month::MARCH, 15).unwrap(),
            },
            ev.clone(),
        ),
        FirmLifecycleRevision::new(
            honored_id.clone(),
            kt("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
        FirmLifecycleRevision::new(
            stressed_id.clone(),
            kt("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
    ];
    let reactivated_reg = FirmLifecycleRegistry::try_new(reactivated_revs.clone()).unwrap();
    let reactivated_cal = report_abc
        .calibrate_insolvency_outcomes(&reactivated_reg, kt("2029-03-01T00:00:00Z"))
        .unwrap();
    assert_eq!(reactivated_cal.realized_distress_count(), 0);
    assert_eq!(reactivated_cal.survived_count(), 3);
    assert_eq!(
        reactivated_cal.scoring_window().start(),
        CivilDate::new(2026, Month::APRIL, 2).unwrap()
    );

    // Late-reported pre-cutoff exit (effective Feb 2026, filed May 2026 without
    // pre-cutoff reactivation) reveals the firm was already delisted at evaluation
    // cutoff and fails closed with FirmAlreadyDelistedAtEvaluationCutoff.
    let mut late_reported_revs = reactivated_revs;
    late_reported_revs.push(FirmLifecycleRevision::new(
        honored_id.clone(),
        kt("2026-05-01T00:00:00Z"),
        FirmLifecycleState::Delisted {
            effective_date: CivilDate::new(2026, Month::FEBRUARY, 20).unwrap(),
            reason: DelistingReason::DistressedDelisting,
            terminal_recovery_per_share: None,
        },
        ev.clone(),
    ));
    let late_reported_reg = FirmLifecycleRegistry::try_new(late_reported_revs).unwrap();
    assert!(matches!(
        report_abc.calibrate_insolvency_outcomes(&late_reported_reg, kt("2029-03-01T00:00:00Z")),
        Err(
            InsolvencyCalibrationError::FirmAlreadyDelistedAtEvaluationCutoff {
                reason: DelistingReason::DistressedDelisting,
                ..
            }
        )
    ));

    // Scoring before horizon end (2028-12-31) fails closed.
    assert!(matches!(
        report_abc.calibrate_insolvency_outcomes(&reg_with_outcomes, kt("2028-06-01T00:00:00Z")),
        Err(InsolvencyCalibrationError::OutcomeCutoffPrecedesHorizonEnd { .. })
    ));
    // Already-delisted firm at evaluation cutoff fails closed during calibration too.
    let already_delisted_full = FirmLifecycleRegistry::try_new([
        FirmLifecycleRevision::new(
            fallen_id.clone(),
            kt("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
        FirmLifecycleRevision::new(
            honored_id.clone(),
            kt("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
        FirmLifecycleRevision::new(
            stressed_id.clone(),
            kt("2025-12-01T00:00:00Z"),
            FirmLifecycleState::Delisted {
                effective_date: CivilDate::new(2025, Month::NOVEMBER, 15).unwrap(),
                reason: DelistingReason::DistressedDelisting,
                terminal_recovery_per_share: None,
            },
            ev,
        ),
    ])
    .unwrap();
    assert!(matches!(
        report_abc
            .calibrate_insolvency_outcomes(&already_delisted_full, kt("2029-03-01T00:00:00Z")),
        Err(InsolvencyCalibrationError::FirmAlreadyDelistedAtEvaluationCutoff { .. })
    ));

    let cal = report_abc
        .calibrate_insolvency_outcomes(&reg_with_outcomes, kt("2029-03-01T00:00:00Z"))
        .unwrap();
    assert_eq!(cal.uncensored_count(), 2);
    assert_eq!(cal.realized_distress_count(), 1);
    assert_eq!(cal.survived_count(), 1);
    assert_eq!(cal.censored_non_distress_exit_count(), 1);
    assert!((cal.observed_distress_rate() - 0.5).abs() < 1e-12);

    // Independently verify predicted_insolvency_probability against raw TrajectoryStatus counts.
    let count_insolvent_frac = |r: &claro::FirmEvaluationReport| {
        let total = r.ensemble().trajectories().len();
        let insolvent = r
            .ensemble()
            .trajectories()
            .iter()
            .filter(|t| matches!(t.status(), TrajectoryStatus::LiquidityInsolvency { .. }))
            .count();
        #[allow(clippy::cast_precision_loss)]
        {
            (insolvent as f64) / (total as f64)
        }
    };
    let p_fallen = count_insolvent_frac(report_abc.report_for(&fallen_id).unwrap());
    let p_stressed = count_insolvent_frac(report_abc.report_for(&stressed_id).unwrap());
    assert!(
        (report_abc
            .report_for(&fallen_id)
            .unwrap()
            .predicted_insolvency_probability()
            - p_fallen)
            .abs()
            < 1e-12
    );
    assert!(
        (report_abc
            .report_for(&stressed_id)
            .unwrap()
            .predicted_insolvency_probability()
            - p_stressed)
            .abs()
            < 1e-12
    );
    let expected_brier = 0.5 * (p_fallen * p_fallen + (p_stressed - 1.0) * (p_stressed - 1.0));
    assert!((cal.brier_score() - expected_brier).abs() < 1e-12);
    assert!(
        ((cal.mean_predicted_insolvency_rate() - cal.observed_distress_rate())
            - cal.calibration_gap())
        .abs()
            < 1e-12
    );
    assert_eq!(cal.per_firm().len(), 3);
    assert!(matches!(
        cal.per_firm()[0].realized_outcome(),
        RealizedHorizonLifecycleOutcome::Survived
    ));
    assert!(matches!(
        cal.per_firm()[1].realized_outcome(),
        RealizedHorizonLifecycleOutcome::NonDistressExit {
            reason: DelistingReason::MergerAcquisition,
            ..
        }
    ));
    assert!(matches!(
        cal.per_firm()[2].realized_outcome(),
        RealizedHorizonLifecycleOutcome::DistressExit {
            reason: DelistingReason::BankruptcyLiquidation,
            ..
        }
    ));

    // All-censored panel returns NoUncensoredFirms.
    let single_merger_report = outcome
        .evaluate_panel(
            &PanelEvaluationRequest {
                panel: &p2026,
                cross_section_metadata: &meta,
                lifecycle_registry: Some(&reg_with_outcomes),
                firms: &[specs_abc[1]],
                periods: &horizon,
                num_paths: 4,
                base_seed: 1,
                temperature: 0.5,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        )
        .unwrap();
    assert_eq!(
        single_merger_report
            .calibrate_insolvency_outcomes(&reg_with_outcomes, kt("2029-03-01T00:00:00Z"))
            .unwrap_err(),
        InsolvencyCalibrationError::NoUncensoredFirms
    );
}

#[test]
fn evaluation_entrypoints_propagate_archetype_guard_to_reject_banks() {
    use scuro::{
        ArchetypeEvidence, FirmAccountingArchetype, FirmArchetypeRegistry, FirmArchetypeRevision,
        UnknownArchetypePolicy,
    };

    let device = NdArrayDevice::Cpu;
    let fixtures = three_firm_multi_year_fixtures(false);
    let shares = test_shares();
    let p2023 = build_panel(kt("2023-04-01T00:00:00Z"), &fixtures);
    let p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &fixtures);
    let p2026 = build_panel(kt("2026-04-01T00:00:00Z"), &fixtures);
    let p2027 = build_panel(kt("2027-04-01T00:00:00Z"), &fixtures);
    let fallen_id = FirmId::new("fallen-firm").unwrap();
    let base_meta = CrossSectionMetadata::new();

    let fold =
        WalkForwardFold::try_new(kt("2025-04-01T00:00:00Z"), kt("2026-04-01T00:00:00Z"), 365)
            .unwrap();
    let dataset = WalkForwardFoldTrainingSet::try_new(
        fold,
        extract_cohort_examples(&p2023, &p2024, &base_meta),
        extract_cohort_examples(&p2026, &p2027, &base_meta),
    )
    .unwrap();
    let world_cfg = FundamentalWorldModelConfig::try_new(
        SixHeadNeuralEncoderConfig::standard(4, 6).unwrap(),
        NeuralTransitionDecoderConfig::standard(6, 8).unwrap(),
    )
    .unwrap();
    let train_cfg = WalkForwardTrainingConfig::try_new(WalkForwardTrainingSpec {
        epochs: 2,
        learning_rate: 0.01,
        weight_decay: 0.0,
        grad_clip_norm: Some(1.0),
        objective: TrainingObjective::GaussianNll,
        encoder_seed: 7,
        decoder_seed: 11,
    })
    .unwrap();
    let outcome = WalkForwardTrainer::train_and_evaluate_fold::<DiffBackend>(
        &world_cfg, &train_cfg, &dataset, &device,
    )
    .unwrap();

    let mut reg = FirmArchetypeRegistry::new();
    reg.insert(
        FirmArchetypeRevision::try_new(
            fallen_id.clone(),
            CivilDate::new(2020, Month::JANUARY, 1).unwrap(),
            kt("2020-01-02T00:00:00Z"),
            FirmAccountingArchetype::Bank,
            ArchetypeEvidence::try_new("sic:6021").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    let guarded_meta =
        CrossSectionMetadata::new().with_archetype_guard(reg, UnknownArchetypePolicy::Reject);

    let horizon = [FiscalPeriod::new(
        CivilDate::new(2026, Month::JANUARY, 1).unwrap(),
        CivilDate::new(2026, Month::DECEMBER, 31).unwrap(),
        Month::DECEMBER,
    )
    .unwrap()];
    let lens = test_lens();
    let target = ReversionTarget::try_new(Decimal::new(5, 2), Decimal::new(1, 1)).unwrap();

    let firm_err = outcome
        .evaluate_firm_panel(
            &FirmEvaluationRequest {
                panel: &p2026,
                cross_section_metadata: &guarded_meta,
                firm: &fallen_id,
                basis: Basis::US_GAAP,
                outstanding_shares: shares,
                periods: &horizon,
                num_paths: 2,
                base_seed: 1,
                temperature: 0.5,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        )
        .unwrap_err();
    assert!(matches!(
        firm_err,
        FirmEvaluationError::Hydrate(claro::HydrationError::NonIndustrialArchetype {
            archetype: FirmAccountingArchetype::Bank
        })
    ));

    let spec = PanelFirmSpec {
        firm: &fallen_id,
        basis: Basis::US_GAAP,
        outstanding_shares: shares,
    };
    let panel_err = outcome
        .evaluate_panel(
            &PanelEvaluationRequest {
                panel: &p2026,
                cross_section_metadata: &guarded_meta,
                lifecycle_registry: None,
                firms: &[spec],
                periods: &horizon,
                num_paths: 2,
                base_seed: 1,
                temperature: 0.5,
                valuation_lens: lens,
                reversion_target: target,
            },
            &device,
        )
        .unwrap_err();
    assert!(matches!(
        panel_err,
        FirmEvaluationError::Hydrate(claro::HydrationError::NonIndustrialArchetype {
            archetype: FirmAccountingArchetype::Bank
        })
    ));
}

#[test]
fn guarded_sequence_extraction_rejects_industrial_to_bank_reclassification_in_outcome_step() {
    use scuro::{
        ArchetypeEvidence, FirmAccountingArchetype, FirmArchetypeRegistry, FirmArchetypeRevision,
        UnknownArchetypePolicy,
    };

    let fixtures = three_firm_multi_year_fixtures(false);
    let shares = test_shares();
    let p2023 = build_panel(kt("2023-04-01T00:00:00Z"), &fixtures);
    let p2024 = build_panel(kt("2024-04-01T00:00:00Z"), &fixtures);
    let p2025 = build_panel(kt("2025-04-01T00:00:00Z"), &fixtures);
    let fallen_id = FirmId::new("fallen-firm").unwrap();

    // Industrial through 2023, then reclassified as Bank effective 2024-06-01
    // (before the 2024 outcome period end and before p2025's cutoff).
    let mut reg = FirmArchetypeRegistry::new();
    reg.insert(
        FirmArchetypeRevision::try_new(
            fallen_id.clone(),
            CivilDate::new(2020, Month::JANUARY, 1).unwrap(),
            kt("2020-01-02T00:00:00Z"),
            FirmAccountingArchetype::IndustrialCommercial,
            ArchetypeEvidence::try_new("sic:ind").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    reg.insert(
        FirmArchetypeRevision::try_new(
            fallen_id.clone(),
            CivilDate::new(2024, Month::JUNE, 1).unwrap(),
            kt("2024-06-15T00:00:00Z"),
            FirmAccountingArchetype::Bank,
            ArchetypeEvidence::try_new("sic:bank-charter").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();

    let guarded_meta = CrossSectionMetadata::new()
        .with_archetype_guard(reg.clone(), UnknownArchetypePolicy::Reject);
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&p2023), &guarded_meta);
    let latent = enc
        .latent_states()
        .iter()
        .find(|s| s.firm() == &fallen_id)
        .unwrap()
        .clone();
    let anchor = claro::hydrate_firm_from_panel_guarded(
        &p2023,
        &fallen_id,
        Basis::US_GAAP,
        shares,
        &reg,
        UnknownArchetypePolicy::Reject,
    )
    .unwrap();

    // Step 1 (2023 outcome, known by p2024) is still industrial, so single-step
    // extraction succeeds.
    assert!(
        CausalTransitionExample::extract_from_panels_guarded(
            latent.clone(),
            &anchor,
            &p2024,
            &reg,
            UnknownArchetypePolicy::Reject,
        )
        .is_ok()
    );

    // Multi-step sequence spanning [p2024, p2025] fails closed because step 2's
    // outcome (2024-12-31, known by p2025) is classified as Bank.
    let err = CausalTransitionExample::extract_sequence_from_panels_guarded(
        latent,
        &anchor,
        &[&p2024, &p2025],
        &reg,
        UnknownArchetypePolicy::Reject,
    )
    .unwrap_err();
    assert_eq!(
        err,
        TrainingExampleError::NonIndustrialArchetype {
            archetype: FirmAccountingArchetype::Bank,
        }
    );
}

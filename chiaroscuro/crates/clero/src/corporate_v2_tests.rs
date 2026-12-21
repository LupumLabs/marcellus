use std::collections::BTreeMap;

use burn_ndarray::{NdArray, NdArrayDevice};
use scuro::{
    ArchetypeEvidence, BalanceSheetSection, CanonicalFundamentalMetric, CorporateStructureLayer,
    CorporateStructureLayerInput, EconomicTime, FirmAccountingArchetype, FirmArchetypeRegistry,
    FirmArchetypeRevision, FirmId, IncomeStatementSection, LeaseAccountingRegime, MAX_CYCLE_YEARS,
    MonetaryUnitFamily, PanelCollisionPolicies, UnknownArchetypePolicy, VendorPeriod,
    VendorPeriodId, VendorPeriodicity, VendorStatementSection, VendorValueKind,
};

use super::*;
use crate::heads::tests::{
    MetricEntry, build_custom_panel, build_firm_statements, build_panel, date, entry, kt,
    make_period_statement,
};
use crate::{
    ActivationKind, HeadMask, PeerAttentionConfig, PeerGroupId, PeerHomogeneity,
    PeerHomogeneityRevision, SixHeadNeuralEncoderConfig, SixHeadNeuralEncoderSpec,
};

type TestBackend = NdArray<f32>;

fn core_industrial_rows(
    year: u16,
    cash: &'static str,
    debt: &'static str,
    rev: &'static str,
    cogs: &'static str,
    ebit: &'static str,
) -> Vec<MetricEntry> {
    use CanonicalFundamentalMetric as M;
    vec![
        entry(M::CashAssets, year, cash),
        entry(M::Receivables, year, "$60"),
        entry(M::Inventories, year, "$40"),
        entry(M::OtherCurrentAssets, year, "$10"),
        entry(M::NetFixedAssets, year, "$100"),
        entry(M::IntangibleAssets, year, "$20"),
        entry(M::TradeAndAccruedCurrentLiabilities, year, "$50"),
        entry(M::ShortTermDebt, year, "$20"),
        entry(M::LongTermDebt, year, debt),
        entry(M::OtherNonCurrentLiabilities, year, "$10"),
        entry(M::PriorEquityClaims, year, "$10"),
        entry(M::CommonBookEquity, year, "$200"),
        entry(M::Revenue, year, rev),
        entry(M::CostOfGoodsSold, year, cogs),
        entry(M::OperatingIncome, year, ebit),
        entry(M::DepreciationAndAmortizationPpe, year, "$20"),
        entry(M::CapitalExpenditures, year, "$15"),
        entry(M::FixedInterestExpense, year, "$10"),
        entry(M::IncomeTaxExpense, year, "$20"),
        entry(M::CurrentIncomeTaxExpense, year, "$15"),
        entry(M::StockBasedCompensation, year, "$5"),
        entry(M::NetIncome, year, "$60"),
        entry(M::CommonDividendsPaid, year, "$30"),
    ]
}

fn assert_v2_slot_layout_and_digest(enc: &SixHeadPanelEncodingV2, panel: &scuro::NormalizedPanel) {
    let lat_a = enc
        .latent_states()
        .iter()
        .find(|s| s.firm().as_str() == "firm-a")
        .unwrap();
    assert_eq!(lat_a.slots().len(), V2_LATENT_SIGNAL_SLOTS);
    assert_eq!(lat_a.fused_vector().len(), V2_FUSED_LATENT_DIM);
    for (idx, slot) in lat_a.slots().iter().enumerate() {
        assert_eq!(lat_a.fused_vector()[2 * idx], slot.value());
        let expected_mask = if slot.is_observed() {
            Binary64Scalar::ONE
        } else {
            Binary64Scalar::ZERO
        };
        assert_eq!(lat_a.fused_vector()[2 * idx + 1], expected_mask);
    }
    assert!(lat_a.slots()[10].is_observed());
    assert!((lat_a.slots()[10].value().get() - (80.0 / 165.0)).abs() < 1e-12);
    assert!(lat_a.slots()[45].is_observed());
    assert!((lat_a.slots()[45].value().get() - 2.0_f64.asinh()).abs() < 1e-12);
    assert_eq!(lat_a.slots()[59].value(), Binary64Scalar::ONE);
    assert_eq!(lat_a.slots()[60].value(), Binary64Scalar::ONE);
    let enc_repeat =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(panel), &CrossSectionMetadata::new());
    assert_eq!(lat_a.digest(), enc_repeat.latent_states()[0].digest());
}

fn expected_scuro_subordination_share() -> f64 {
    let nn =
        |v: i64| NonNegativeMoney::try_from(Money::new(Decimal::from(v), Currency::USD)).unwrap();
    let layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: nn(120),
        restricted_cash: nn(30),
        cross_shareholdings_and_investments: nn(45),
        equity_method_investments: nn(0),
        non_depreciable_land: nn(0),
        lifo_reserve: nn(12),
        right_of_use_assets: nn(30),
        lease_liabilities: nn(30),
        lease_regime: LeaseAccountingRegime::CapitalizedAsc842Ifrs16,
        parent_debt: nn(60),
        subsidiary_debt: nn(60),
        underfunded_pension_liability: nn(0),
        non_controlling_interest: nn(20),
        preferred_equity_effective_par: nn(10),
        cumulative_preferred_arrears: nn(15),
    })
    .unwrap();
    layer
        .structural_subordination_share()
        .unwrap()
        .unwrap()
        .to_string()
        .parse::<f64>()
        .unwrap()
}

#[test]
fn v2_encoder_captures_float_regime_verdad_deleveraging_and_cycle_phase() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let f23 = kt("2024-02-15T00:00:00Z");
    let f24 = kt("2025-02-15T00:00:00Z");
    let f25 = kt("2026-02-15T00:00:00Z");

    let mut a23 = core_industrial_rows(2023, "$50", "$200", "$400", "$200", "$40");
    let mut a24 = core_industrial_rows(2024, "$80", "$160", "$400", "$200", "$60");
    let mut a25 = core_industrial_rows(2025, "$120", "$100", "$400", "$180", "$100");
    // PriorEquityClaims ($30) aggregates NonControllingInterest ($20) + preferred ($10).
    for item in &mut a25 {
        if item.metric == M::PriorEquityClaims {
            item.value = "$30";
        }
    }
    a23.push(entry(M::DeferredRevenue, 2023, "$0"));
    a24.push(entry(M::DeferredRevenue, 2024, "$0"));
    a25.extend([
        entry(M::DeferredRevenue, 2025, "$0"),
        entry(M::RestrictedCash, 2025, "$30"),
        entry(M::CrossShareholdingsAndInvestments, 2025, "$45"),
        entry(M::SubsidiaryDebt, 2025, "$60"),
        entry(M::ParentDebt, 2025, "$60"),
        entry(M::NonControllingInterest, 2025, "$20"),
        entry(M::LeaseLiabilities, 2025, "$30"),
        entry(M::LifoReserve, 2025, "$12"),
        entry(M::CumulativePreferredArrears, 2025, "$15"),
    ]);

    let mut b23 = core_industrial_rows(2023, "$100", "$0", "$400", "$160", "$100");
    let mut b24 = core_industrial_rows(2024, "$120", "$0", "$400", "$160", "$80");
    let mut b25 = core_industrial_rows(2025, "$140", "$0", "$400", "$160", "$40");
    b23.push(entry(M::DeferredRevenue, 2023, "$300"));
    b24.push(entry(M::DeferredRevenue, 2024, "$300"));
    b25.push(entry(M::DeferredRevenue, 2025, "$300"));

    let panel = build_panel(
        cutoff,
        &[
            (
                "firm-a",
                "ent-a-23",
                vec![build_firm_statements("ent-a-23", "d23", f23, &a23)],
            ),
            (
                "firm-a",
                "ent-a-24",
                vec![build_firm_statements("ent-a-24", "d24", f24, &a24)],
            ),
            (
                "firm-a",
                "ent-a-25",
                vec![build_firm_statements("ent-a-25", "d25", f25, &a25)],
            ),
            (
                "firm-b",
                "ent-b-23",
                vec![build_firm_statements("ent-b-23", "d23", f23, &b23)],
            ),
            (
                "firm-b",
                "ent-b-24",
                vec![build_firm_statements("ent-b-24", "d24", f24, &b24)],
            ),
            (
                "firm-b",
                "ent-b-25",
                vec![build_firm_statements("ent-b-25", "d25", f25, &b25)],
            ),
        ],
    );

    let enc =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap_a = enc
        .snapshots()
        .iter()
        .find(|s| s.firm().as_str() == "firm-a")
        .unwrap();
    let snap_b = enc
        .snapshots()
        .iter()
        .find(|s| s.firm().as_str() == "firm-b")
        .unwrap();
    let ext_a = snap_a.extensions();
    let ext_b = snap_b.extensions();

    assert_eq!(ext_a.is_customer_funded_float(), Some(false));
    assert!(ext_a.pre_tax_ronta().unwrap().get() > 0.0);
    assert_eq!(ext_a.consecutive_deleveraging_years(), Some(2));
    assert!(ext_a.prior_year_net_debt_paydown_to_assets().unwrap().get() > 0.0);
    assert!(ext_a.operating_margin_vs_cycle_median().unwrap().get() > 0.05);
    assert_eq!(ext_a.has_lifo_reserve(), Some(true));
    assert_eq!(ext_a.has_capitalized_leases(), Some(true));
    let scuro_share = expected_scuro_subordination_share();
    assert!((ext_a.structural_subordination_share().unwrap().get() - (80.0 / 165.0)).abs() < 1e-12);
    assert!((ext_a.structural_subordination_share().unwrap().get() - scuro_share).abs() < 1e-12);
    assert!((ext_a.current_tax_share_of_total_tax().unwrap().get() - 0.75).abs() < 1e-12);
    assert!((ext_a.gross_margin().unwrap().get() - 0.55).abs() < 1e-12);

    assert_eq!(ext_b.is_customer_funded_float(), Some(true));
    assert_eq!(ext_b.pre_tax_ronta(), None);
    assert!(ext_b.operating_margin_vs_cycle_median().unwrap().get() < -0.05);
    assert_eq!(ext_b.gross_margin_mad().unwrap().get(), 0.0);
    assert_v2_slot_layout_and_digest(&enc, &panel);
}

#[test]
fn v2_zombie_streak_resets_on_missing_year_and_invalid_v2_does_not_alias_zero() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let f22 = kt("2023-02-15T00:00:00Z");
    let f24 = kt("2025-02-15T00:00:00Z");

    let mut y22 = core_industrial_rows(2022, "$20", "$200", "$200", "$150", "$5");
    y22.push(entry(M::CashInterestPaid, 2022, "$20"));
    let mut y24 = core_industrial_rows(2024, "$20", "$200", "$200", "$150", "$5");
    y24.push(entry(M::CashInterestPaid, 2024, "$20"));
    y24.push(entry(M::DeferredRevenue, 2024, "-$10"));

    let panel = build_panel(
        cutoff,
        &[
            (
                "firm-z",
                "ent-z-22",
                vec![build_firm_statements("ent-z-22", "d22", f22, &y22)],
            ),
            (
                "firm-z",
                "ent-z-24",
                vec![build_firm_statements("ent-z-24", "d24", f24, &y24)],
            ),
        ],
    );
    let enc =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let ext = enc.snapshots()[0].extensions();
    assert_eq!(ext.consecutive_sub_1x_interest_years(), Some(1));
    assert_eq!(ext.is_customer_funded_float(), None);
    assert_eq!(ext.pre_tax_ronta(), None);
}

#[test]
fn v2_missing_latest_inputs_clear_streaks_to_none_and_reject_inconsistent_prior_equity() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let f23 = kt("2024-02-15T00:00:00Z");
    let f24 = kt("2025-02-15T00:00:00Z");
    let f25 = kt("2026-02-15T00:00:00Z");

    let mut y23 = core_industrial_rows(2023, "$20", "$200", "$200", "$150", "$5");
    y23.push(entry(M::CashInterestPaid, 2023, "$20"));
    let mut y24 = core_industrial_rows(2024, "$40", "$150", "$200", "$150", "$5");
    y24.push(entry(M::CashInterestPaid, 2024, "$20"));
    // Latest year 2025 omits OperatingIncome and Debt, so both streaks cannot be
    // evaluated at the latest year and must be None (unobserved), NOT Some(0).
    let y25 = vec![
        entry(M::Revenue, 2025, "$200"),
        entry(M::SubsidiaryDebt, 2025, "$60"),
        entry(M::ParentDebt, 2025, "$60"),
        entry(M::NonControllingInterest, 2025, "$20"),
        // Contradictory PriorEquityClaims ($10) < NonControllingInterest ($20).
        entry(M::PriorEquityClaims, 2025, "$10"),
    ];
    let panel = build_panel(
        cutoff,
        &[
            (
                "firm-gap",
                "ent-g-23",
                vec![build_firm_statements("ent-g-23", "d23", f23, &y23)],
            ),
            (
                "firm-gap",
                "ent-g-24",
                vec![build_firm_statements("ent-g-24", "d24", f24, &y24)],
            ),
            (
                "firm-gap",
                "ent-g-25",
                vec![build_firm_statements("ent-g-25", "d25", f25, &y25)],
            ),
        ],
    );
    let enc =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let ext = enc.snapshots()[0].extensions();
    let lat = &enc.latent_states()[0];
    assert_eq!(ext.consecutive_deleveraging_years(), None);
    assert_eq!(ext.consecutive_sub_1x_interest_years(), None);
    assert!(!lat.slots()[45].is_observed());
    assert!(!lat.slots()[46].is_observed());
    assert_eq!(ext.structural_subordination_share(), None);
}

fn build_sector_isolation_fixture() -> (
    scuro::NormalizedPanel,
    scuro::NormalizedPanel,
    CrossSectionMetadata,
) {
    let cutoff = kt("2026-04-01T00:00:00Z");
    let f25 = kt("2026-02-15T00:00:00Z");
    let eff = date(2025, 1, 1);

    let ind_a = core_industrial_rows(2025, "$100", "$50", "$500", "$200", "$100");
    let bank_1 = core_industrial_rows(2025, "$500", "$100", "$500", "$100", "$200");
    let bank_1_mut = core_industrial_rows(2025, "$500", "$100", "$500", "$450", "-$50");

    let panel_1 = build_panel(
        cutoff,
        &[
            (
                "firm-ind",
                "ent-ind",
                vec![build_firm_statements("ent-ind", "d25", f25, &ind_a)],
            ),
            (
                "firm-bank",
                "ent-bank",
                vec![build_firm_statements("ent-bank", "d25", f25, &bank_1)],
            ),
        ],
    );
    let panel_2 = build_panel(
        cutoff,
        &[
            (
                "firm-ind",
                "ent-ind",
                vec![build_firm_statements("ent-ind", "d25", f25, &ind_a)],
            ),
            (
                "firm-bank",
                "ent-bank",
                vec![build_firm_statements("ent-bank", "d25", f25, &bank_1_mut)],
            ),
        ],
    );

    let shared_group = PeerGroupId::try_new("noisy-shared-group").unwrap();
    let mut meta = CrossSectionMetadata::new();
    for id in ["firm-ind", "firm-bank"] {
        meta.insert(
            FirmId::new(id).unwrap(),
            PeerHomogeneityRevision::try_new(f25, "sic:shared", PeerHomogeneity::Homogeneous)
                .unwrap()
                .with_peer_group(shared_group.clone()),
        )
        .unwrap();
    }
    let mut reg = FirmArchetypeRegistry::new();
    for (id, arch) in [
        ("firm-ind", FirmAccountingArchetype::IndustrialCommercial),
        ("firm-bank", FirmAccountingArchetype::Bank),
    ] {
        reg.insert(
            FirmArchetypeRevision::try_new(
                FirmId::new(id).unwrap(),
                eff,
                f25,
                arch,
                ArchetypeEvidence::try_new("sic:sector").unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
    }
    (
        panel_1,
        panel_2,
        meta.with_archetype_guard(reg, UnknownArchetypePolicy::Reject),
    )
}

#[test]
fn archetype_guard_isolates_peer_ranks_and_neural_peer_attention_across_sectors() {
    let (panel_1, panel_2, meta) = build_sector_isolation_fixture();

    let v2_1 = SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel_1), &meta);
    let v2_2 = SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel_2), &meta);
    let bank_v2 = v2_1
        .snapshots()
        .iter()
        .find(|s| s.firm().as_str() == "firm-bank")
        .unwrap();
    assert_eq!(bank_v2.extensions().pre_tax_ronta(), None);
    assert_eq!(bank_v2.extensions().gross_profit_to_tangible_assets(), None);
    let ind_v2_snap_1 = v2_1
        .snapshots()
        .iter()
        .find(|s| s.firm().as_str() == "firm-ind")
        .unwrap();
    assert_eq!(ind_v2_snap_1.extensions().sector_peer_count(), 1);
    assert_eq!(
        ind_v2_snap_1.extensions().operating_margin_rank(),
        Binary64Scalar::try_new(0.5)
    );
    let ind_v2_1 = v2_1
        .latent_states()
        .iter()
        .find(|s| s.firm().as_str() == "firm-ind")
        .unwrap();
    let ind_v2_2 = v2_2
        .latent_states()
        .iter()
        .find(|s| s.firm().as_str() == "firm-ind")
        .unwrap();
    assert_eq!(ind_v2_1.fused_vector(), ind_v2_2.fused_vector());

    // For neural peer attention isolation, mutate the bank's EBIT from $200 to
    // $300 (keeping rank ordering unchanged so v1 input states for firm-ind are
    // identical) and verify firm-ind's attention output is invariant under guard.
    let cutoff = kt("2026-04-01T00:00:00Z");
    let f25 = kt("2026-02-15T00:00:00Z");
    let ind_a = core_industrial_rows(2025, "$100", "$50", "$500", "$200", "$100");
    let bank_alt = core_industrial_rows(2025, "$500", "$100", "$500", "$50", "$300");
    let panel_alt = build_panel(
        cutoff,
        &[
            (
                "firm-ind",
                "ent-ind",
                vec![build_firm_statements("ent-ind", "d25", f25, &ind_a)],
            ),
            (
                "firm-bank",
                "ent-bank",
                vec![build_firm_statements("ent-bank", "d25", f25, &bank_alt)],
            ),
        ],
    );
    let enc_1 = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_1), &meta);
    let enc_alt = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_alt), &meta);
    let cfg = SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
        head_dim: 4,
        latent_dim: 8,
        fusion_depth: 1,
        activation: ActivationKind::Gelu,
        head_mask: HeadMask::ALL,
        peer_attention: Some(
            PeerAttentionConfig::try_new(2)
                .unwrap()
                .with_archetype_isolation(),
        ),
    })
    .unwrap();
    let device = NdArrayDevice::Cpu;
    let neural = cfg.init::<TestBackend>(42, &device);
    let batch_1 = neural
        .encode_panel_with_peers(&enc_1, &meta, &device)
        .unwrap();
    let batch_alt = neural
        .encode_panel_with_peers(&enc_alt, &meta, &device)
        .unwrap();
    let ind_id = FirmId::new("firm-ind").unwrap();
    let z1: Vec<f32> = batch_1
        .firm_latent_z(&ind_id)
        .unwrap()
        .into_data()
        .to_vec()
        .unwrap();
    let z_alt: Vec<f32> = batch_alt
        .firm_latent_z(&ind_id)
        .unwrap()
        .into_data()
        .to_vec()
        .unwrap();
    assert_eq!(
        z1, z_alt,
        "bank mutation must not leak into industrial peer attention"
    );
}

#[test]
fn neural_panel_and_states_with_peers_match_when_archetype_reclassifies_before_cutoff() {
    let cutoff = kt("2026-04-01T00:00:00Z");
    let f25 = kt("2026-02-15T00:00:00Z");
    let reclass_obs = kt("2026-03-01T00:00:00Z");
    let ind_a = core_industrial_rows(2025, "$100", "$50", "$500", "$200", "$100");
    let firm_b = core_industrial_rows(2025, "$200", "$80", "$500", "$150", "$180");
    let panel = build_panel(
        cutoff,
        &[
            (
                "firm-a",
                "ent-a",
                vec![build_firm_statements("ent-a", "d25", f25, &ind_a)],
            ),
            (
                "firm-b",
                "ent-b",
                vec![build_firm_statements("ent-b", "d25", f25, &firm_b)],
            ),
        ],
    );
    let shared_group = PeerGroupId::try_new("reclass-group").unwrap();
    let mut meta = CrossSectionMetadata::new();
    for id in ["firm-a", "firm-b"] {
        meta.insert(
            FirmId::new(id).unwrap(),
            PeerHomogeneityRevision::try_new(f25, "sic:shared", PeerHomogeneity::Homogeneous)
                .unwrap()
                .with_peer_group(shared_group.clone()),
        )
        .unwrap();
    }
    let mut reg = FirmArchetypeRegistry::new();
    reg.insert(
        FirmArchetypeRevision::try_new(
            FirmId::new("firm-a").unwrap(),
            date(2025, 1, 1),
            f25,
            FirmAccountingArchetype::IndustrialCommercial,
            ArchetypeEvidence::try_new("sic:ind").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    // firm-b was IndustrialCommercial at its 2025-12-31 balance sheet date, then
    // reclassified to Bank effective 2026-02-01 (between balance sheet and cutoff).
    reg.insert(
        FirmArchetypeRevision::try_new(
            FirmId::new("firm-b").unwrap(),
            date(2025, 1, 1),
            f25,
            FirmAccountingArchetype::IndustrialCommercial,
            ArchetypeEvidence::try_new("sic:ind").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    reg.insert(
        FirmArchetypeRevision::try_new(
            FirmId::new("firm-b").unwrap(),
            date(2026, 2, 1),
            reclass_obs,
            FirmAccountingArchetype::Bank,
            ArchetypeEvidence::try_new("sic:bank").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    let meta = meta.with_archetype_guard(reg, UnknownArchetypePolicy::Reject);

    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &meta);
    let cfg = SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
        head_dim: 4,
        latent_dim: 8,
        fusion_depth: 1,
        activation: ActivationKind::Gelu,
        head_mask: HeadMask::ALL,
        peer_attention: Some(
            PeerAttentionConfig::try_new(2)
                .unwrap()
                .with_archetype_isolation(),
        ),
    })
    .unwrap();
    let device = NdArrayDevice::Cpu;
    let neural = cfg.init::<TestBackend>(7, &device);
    let by_panel = neural
        .encode_panel_with_peers(&enc, &meta, &device)
        .unwrap();
    let by_states = neural
        .encode_states_with_peers(enc.latent_states(), &meta, &device)
        .unwrap();
    let z_panel: Vec<f32> = by_panel.latent_z().clone().into_data().to_vec().unwrap();
    let z_states: Vec<f32> = by_states.latent_z().clone().into_data().to_vec().unwrap();
    assert_eq!(z_panel, z_states);
}

#[test]
fn v2_encoder_preserves_causal_cutoff_invariance_against_post_cutoff_restatements() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let f25 = kt("2026-02-15T00:00:00Z");
    let post_cutoff = kt("2026-06-01T00:00:00Z");

    let mut base = core_industrial_rows(2025, "$100", "$50", "$500", "$200", "$100");
    base.push(entry(M::DeferredRevenue, 2025, "$20"));
    let mut restated = core_industrial_rows(2025, "$999", "$999", "$500", "$490", "$1");
    restated.push(entry(M::DeferredRevenue, 2025, "$500"));

    let clean_panel = build_panel(
        cutoff,
        &[(
            "firm-c",
            "ent-c",
            vec![build_firm_statements("ent-c", "d25", f25, &base)],
        )],
    );
    let future_panel = build_panel(
        cutoff,
        &[(
            "firm-c",
            "ent-c",
            vec![
                build_firm_statements("ent-c", "d25", f25, &base),
                build_firm_statements("ent-c", "d25-post", post_cutoff, &restated),
            ],
        )],
    );
    let meta = CrossSectionMetadata::new();
    let enc_clean = SixHeadEncoderV2::encode(&FeaturePanel::extract(&clean_panel), &meta);
    let enc_future = SixHeadEncoderV2::encode(&FeaturePanel::extract(&future_panel), &meta);
    assert_eq!(
        enc_clean.latent_states()[0].fused_vector(),
        enc_future.latent_states()[0].fused_vector()
    );
    assert_eq!(
        enc_clean.snapshots()[0].extensions(),
        enc_future.snapshots()[0].extensions()
    );
}

#[test]
fn v2_selector_ignores_invalid_only_period() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);

    // Invalid-only 2025 period (negative Revenue/COGS) must not displace valid 2024.
    let s_inv = make_period_statement(
        "chiaro",
        "ent-inv",
        "d-inv",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy24").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy25").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::Revenue, "fy24", "$400", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "fy24", "$200", VendorValueKind::Amount),
            (M::Revenue, "fy25", "-$100", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "fy25", "-$50", VendorValueKind::Amount),
        ],
    );
    let mut times = BTreeMap::new();
    times.insert(
        ("d-inv".to_owned(), "fy24".to_owned()),
        EconomicTime::duration(date(2024, 1, 1), date(2024, 12, 31)).unwrap(),
    );
    times.insert(
        ("d-inv".to_owned(), "fy25".to_owned()),
        EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
    );
    let panel_inv = build_custom_panel(
        cutoff,
        "firm-inv",
        vec![("chiaro", "ent-inv", vec![s_inv])],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc_inv = SixHeadEncoderV2::encode(
        &FeaturePanel::extract(&panel_inv),
        &CrossSectionMetadata::new(),
    );
    assert!(
        (enc_inv.snapshots()[0]
            .extensions()
            .gross_margin()
            .unwrap()
            .get()
            - 0.5)
            .abs()
            < 1e-12
    );
}

#[test]
fn v2_selector_masks_ambiguous_latest_end_date() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);

    // Two conflicting valid durations ending 2025-12-31 from separate entities
    // bound to the same firm must mask latest flow instead of falling back to 2024.
    let s_amb_a = make_period_statement(
        "chiaro",
        "ent-amb-a",
        "d-amb-a",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy24").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy25a").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::Revenue, "fy24", "$400", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "fy24", "$200", VendorValueKind::Amount),
            (M::Revenue, "fy25a", "$500", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "fy25a", "$200", VendorValueKind::Amount),
        ],
    );
    let s_amb_b = make_period_statement(
        "chiaro",
        "ent-amb-b",
        "d-amb-b",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25b").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::Revenue, "fy25b", "$520", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "fy25b", "$210", VendorValueKind::Amount),
        ],
    );
    let mut times_amb = BTreeMap::new();
    times_amb.insert(
        ("d-amb-a".to_owned(), "fy24".to_owned()),
        EconomicTime::duration(date(2024, 1, 1), date(2024, 12, 31)).unwrap(),
    );
    times_amb.insert(
        ("d-amb-a".to_owned(), "fy25a".to_owned()),
        EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
    );
    times_amb.insert(
        ("d-amb-b".to_owned(), "fy25b".to_owned()),
        EconomicTime::duration(date(2025, 1, 2), date(2025, 12, 31)).unwrap(),
    );
    let panel_amb = build_custom_panel(
        cutoff,
        "firm-amb",
        vec![
            ("chiaro", "ent-amb-a", vec![s_amb_a]),
            ("chiaro", "ent-amb-b", vec![s_amb_b]),
        ],
        &times_amb,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc_amb = SixHeadEncoderV2::encode(
        &FeaturePanel::extract(&panel_amb),
        &CrossSectionMetadata::new(),
    );
    assert_eq!(enc_amb.snapshots()[0].extensions().gross_margin(), None);
}

#[test]
fn v2_cycle_excludes_overlapping_annual_periods_and_caps_at_max_cycle_years() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);

    // Two overlapping 12-month periods with different end dates must both be
    // excluded from cycle statistics so they cannot produce a 2-year payout or median.
    let s_ov = make_period_statement(
        "chiaro",
        "ent-ov",
        "d-ov",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![
            VendorPeriod::annual(VendorPeriodId::new("p1").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("p2").unwrap(), date(2025, 6, 30)),
        ],
        &[
            (M::Revenue, "p1", "$400", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "p1", "$200", VendorValueKind::Amount),
            (M::OperatingIncome, "p1", "$80", VendorValueKind::Amount),
            (M::NetIncome, "p1", "$60", VendorValueKind::Amount),
            (M::CommonDividendsPaid, "p1", "$30", VendorValueKind::Amount),
            (M::Revenue, "p2", "$400", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "p2", "$180", VendorValueKind::Amount),
            (M::OperatingIncome, "p2", "$100", VendorValueKind::Amount),
            (M::NetIncome, "p2", "$70", VendorValueKind::Amount),
            (M::CommonDividendsPaid, "p2", "$35", VendorValueKind::Amount),
        ],
    );
    let mut times = BTreeMap::new();
    times.insert(
        ("d-ov".to_owned(), "p1".to_owned()),
        EconomicTime::duration(date(2024, 1, 1), date(2024, 12, 31)).unwrap(),
    );
    times.insert(
        ("d-ov".to_owned(), "p2".to_owned()),
        EconomicTime::duration(date(2024, 7, 1), date(2025, 6, 30)).unwrap(),
    );
    let panel_ov = build_custom_panel(
        cutoff,
        "firm-ov",
        vec![("chiaro", "ent-ov", vec![s_ov])],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc_ov = SixHeadEncoderV2::encode(
        &FeaturePanel::extract(&panel_ov),
        &CrossSectionMetadata::new(),
    );
    let ext_ov = enc_ov.snapshots()[0].extensions();
    assert_eq!(ext_ov.cumulative_payout_ratio(), None);
    assert_eq!(ext_ov.operating_margin_vs_cycle_median(), None);
    assert_eq!(ext_ov.gross_margin_mad(), None);

    // 68 contiguous zombie years must be capped at trailing MAX_CYCLE_YEARS (64).
    let mut rows = Vec::new();
    for year in 1958_u16..=2025_u16 {
        rows.extend([
            entry(M::ShortTermDebt, year, "$20"),
            entry(M::LongTermDebt, year, "$200"),
            entry(M::Revenue, year, "$200"),
            entry(M::OperatingIncome, year, "$5"),
            entry(M::CashInterestPaid, year, "$20"),
        ]);
    }
    let panel_long = build_panel(
        cutoff,
        &[(
            "firm-long",
            "ent-long",
            vec![build_firm_statements("ent-long", "dlong", obs, &rows)],
        )],
    );
    let enc_long = SixHeadEncoderV2::encode(
        &FeaturePanel::extract(&panel_long),
        &CrossSectionMetadata::new(),
    );
    assert_eq!(
        enc_long.snapshots()[0]
            .extensions()
            .consecutive_sub_1x_interest_years(),
        Some(MAX_CYCLE_YEARS)
    );
}

fn build_mixed_cadence_statements(
    obs: KnowledgeTime,
) -> (
    scuro::VendorStatement,
    scuro::VendorStatement,
    scuro::VendorStatement,
    BTreeMap<(String, String), EconomicTime>,
) {
    use CanonicalFundamentalMetric as M;
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);
    let bs_sec = VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets);
    let quarterly_income = make_period_statement(
        "chiaro",
        "ent-q",
        "q-is",
        obs,
        VendorPeriodicity::Quarterly,
        "Income Statement",
        is_sec,
        vec![
            VendorPeriod::quarterly(VendorPeriodId::new("q3").unwrap(), date(2025, 9, 30)),
            VendorPeriod::quarterly(VendorPeriodId::new("q4").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::Revenue, "q3", "$100", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "q3", "$60", VendorValueKind::Amount),
            (M::OperatingIncome, "q3", "$20", VendorValueKind::Amount),
            (M::Revenue, "q4", "$100", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "q4", "$40", VendorValueKind::Amount),
            (M::OperatingIncome, "q4", "$30", VendorValueKind::Amount),
        ],
    );
    let annual_income = make_period_statement(
        "chiaro",
        "ent-q",
        "a-is",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy24").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy25").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::Revenue, "fy24", "$400", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "fy24", "$200", VendorValueKind::Amount),
            (M::Revenue, "fy25", "$400", VendorValueKind::Amount),
            (M::CostOfGoodsSold, "fy25", "$180", VendorValueKind::Amount),
        ],
    );
    let annual_balance = make_period_statement(
        "chiaro",
        "ent-q",
        "a-bs",
        obs,
        VendorPeriodicity::Annual,
        "Balance Sheet",
        bs_sec,
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy24").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy25").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::CashAssets, "fy24", "$50", VendorValueKind::Amount),
            (M::Receivables, "fy24", "$50", VendorValueKind::Amount),
            (M::Inventories, "fy24", "$50", VendorValueKind::Amount),
            (M::OtherCurrentAssets, "fy24", "$0", VendorValueKind::Amount),
            (M::NetFixedAssets, "fy24", "$50", VendorValueKind::Amount),
            (M::IntangibleAssets, "fy24", "$0", VendorValueKind::Amount),
            (M::ShortTermDebt, "fy24", "$20", VendorValueKind::Amount),
            (M::LongTermDebt, "fy24", "$80", VendorValueKind::Amount),
            (M::CashAssets, "fy25", "$70", VendorValueKind::Amount),
            (M::Receivables, "fy25", "$50", VendorValueKind::Amount),
            (M::Inventories, "fy25", "$50", VendorValueKind::Amount),
            (M::OtherCurrentAssets, "fy25", "$0", VendorValueKind::Amount),
            (M::NetFixedAssets, "fy25", "$50", VendorValueKind::Amount),
            (M::IntangibleAssets, "fy25", "$0", VendorValueKind::Amount),
            (M::ShortTermDebt, "fy25", "$20", VendorValueKind::Amount),
            (M::LongTermDebt, "fy25", "$60", VendorValueKind::Amount),
        ],
    );
    let mut times = BTreeMap::new();
    times.insert(
        ("q-is".to_owned(), "q3".to_owned()),
        EconomicTime::duration(date(2025, 7, 1), date(2025, 9, 30)).unwrap(),
    );
    times.insert(
        ("q-is".to_owned(), "q4".to_owned()),
        EconomicTime::duration(date(2025, 10, 1), date(2025, 12, 31)).unwrap(),
    );
    times.insert(
        ("a-is".to_owned(), "fy24".to_owned()),
        EconomicTime::duration(date(2024, 1, 1), date(2024, 12, 31)).unwrap(),
    );
    times.insert(
        ("a-is".to_owned(), "fy25".to_owned()),
        EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
    );
    times.insert(
        ("a-bs".to_owned(), "fy24".to_owned()),
        EconomicTime::instant(date(2024, 12, 31)),
    );
    times.insert(
        ("a-bs".to_owned(), "fy25".to_owned()),
        EconomicTime::instant(date(2025, 12, 31)),
    );
    (quarterly_income, annual_income, annual_balance, times)
}

#[test]
fn v2_near_horizon_aligns_with_quarterly_and_mixed_cadence() {
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let (quarterly_income, annual_income, annual_balance, times) =
        build_mixed_cadence_statements(obs);

    let q_only = build_custom_panel(
        cutoff,
        "firm-q",
        vec![("chiaro", "ent-q", vec![quarterly_income.clone()])],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc_q = SixHeadEncoderV2::encode(
        &FeaturePanel::extract(&q_only),
        &CrossSectionMetadata::new(),
    );
    assert!(
        (enc_q.snapshots()[0]
            .extensions()
            .gross_margin_change()
            .unwrap()
            .get()
            - 0.20)
            .abs()
            < 1e-12
    );

    let mixed = build_custom_panel(
        cutoff,
        "firm-q",
        vec![(
            "chiaro",
            "ent-q",
            vec![quarterly_income, annual_income, annual_balance],
        )],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc_m =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&mixed), &CrossSectionMetadata::new());
    let snap_m = &enc_m.snapshots()[0];
    assert_eq!(
        snap_m.base().near_horizon().cadence(),
        Some(VendorPeriodicity::Quarterly)
    );
    assert!((snap_m.extensions().gross_margin_change().unwrap().get() - 0.20).abs() < 1e-12);
    assert!(
        (snap_m
            .extensions()
            .prior_year_net_debt_paydown_to_assets()
            .unwrap()
            .get()
            - 0.20)
            .abs()
            < 1e-12
    );
}

#[test]
fn v2_cycle_mad_is_true_median_and_cycle_phase_avoids_binary64_cancellation() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");

    // Asymmetric gross margins [0.5, 0.5, 0.875] have true MAD = 0.0 (mean AD = 0.125).
    // Tiny EBIT step 10^16 -> 10^16 -> 10^16 + 1 over revenue 10^17 has exact
    // latest - median = 1e-17, which would cancel to 0.0 under premature f64 rounding.
    let rows = vec![
        entry(M::Revenue, 2023, "$100000000000000000"),
        entry(M::CostOfGoodsSold, 2023, "$50000000000000000"),
        entry(M::OperatingIncome, 2023, "$10000000000000000"),
        entry(M::Revenue, 2024, "$100000000000000000"),
        entry(M::CostOfGoodsSold, 2024, "$50000000000000000"),
        entry(M::OperatingIncome, 2024, "$10000000000000000"),
        entry(M::Revenue, 2025, "$100000000000000000"),
        entry(M::CostOfGoodsSold, 2025, "$12500000000000000"),
        entry(M::OperatingIncome, 2025, "$10000000000000001"),
    ];
    let panel = build_panel(
        cutoff,
        &[(
            "firm-prec",
            "ent-prec",
            vec![build_firm_statements("ent-prec", "dprec", obs, &rows)],
        )],
    );
    let enc =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let ext = enc.snapshots()[0].extensions();
    assert_eq!(ext.gross_margin_mad().unwrap().get(), 0.0);
    let delta = ext.operating_margin_vs_cycle_median().unwrap().get();
    assert!(
        (delta - 1e-17).abs() <= 1e-30,
        "expected exact 1e-17 cycle-phase delta without cancellation, got {delta:e}"
    );
}

#[test]
fn legacy_v1_neural_peer_attention_preserves_unpartitioned_behavior_and_serde() {
    let legacy_json = r#"{"num_heads":2}"#;
    let decoded: PeerAttentionConfig = serde_json::from_str(legacy_json).unwrap();
    assert!(!decoded.isolate_by_archetype());
    assert_eq!(serde_json::to_string(&decoded).unwrap(), legacy_json);
    let isolated = decoded.with_archetype_isolation();
    assert!(isolated.isolate_by_archetype());
    let roundtrip: PeerAttentionConfig =
        serde_json::from_str(&serde_json::to_string(&isolated).unwrap()).unwrap();
    assert_eq!(roundtrip, isolated);

    let (panel_1, _, guarded_meta) = build_sector_isolation_fixture();
    let cutoff = kt("2026-04-01T00:00:00Z");
    let f25 = kt("2026-02-15T00:00:00Z");
    let ind_a = core_industrial_rows(2025, "$100", "$50", "$500", "$200", "$100");
    let bank_alt = core_industrial_rows(2025, "$500", "$100", "$500", "$50", "$300");
    let panel_alt = build_panel(
        cutoff,
        &[
            (
                "firm-ind",
                "ent-ind",
                vec![build_firm_statements("ent-ind", "d25", f25, &ind_a)],
            ),
            (
                "firm-bank",
                "ent-bank",
                vec![build_firm_statements("ent-bank", "d25", f25, &bank_alt)],
            ),
        ],
    );
    let enc_1 = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_1), &guarded_meta);
    let enc_alt = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_alt), &guarded_meta);
    let legacy_cfg = SixHeadNeuralEncoderConfig::try_new(SixHeadNeuralEncoderSpec {
        head_dim: 4,
        latent_dim: 8,
        fusion_depth: 1,
        activation: ActivationKind::Gelu,
        head_mask: HeadMask::ALL,
        peer_attention: Some(decoded),
    })
    .unwrap();
    let device = NdArrayDevice::Cpu;
    let neural = legacy_cfg.init::<TestBackend>(42, &device);
    let ind_id = FirmId::new("firm-ind").unwrap();
    let z1: Vec<f32> = neural
        .encode_panel_with_peers(&enc_1, &guarded_meta, &device)
        .unwrap()
        .firm_latent_z(&ind_id)
        .unwrap()
        .into_data()
        .to_vec()
        .unwrap();
    let z_alt: Vec<f32> = neural
        .encode_panel_with_peers(&enc_alt, &guarded_meta, &device)
        .unwrap()
        .firm_latent_z(&ind_id)
        .unwrap()
        .into_data()
        .to_vec()
        .unwrap();
    assert_ne!(
        z1, z_alt,
        "legacy v1 neural checkpoints must preserve unpartitioned mixed-peer attention"
    );
}

fn build_wrong_shape_base_statements(
    obs: KnowledgeTime,
) -> (scuro::VendorStatement, scuro::VendorStatement) {
    use CanonicalFundamentalMetric as M;
    let bs_sec = VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets);
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);
    let bs = make_period_statement(
        "chiaro",
        "ent-shape",
        "bs",
        obs,
        VendorPeriodicity::Annual,
        "Balance Sheet",
        bs_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::CashAssets, "fy25", "$50", VendorValueKind::Amount),
            (M::Receivables, "fy25", "$60", VendorValueKind::Amount),
            (M::Inventories, "fy25", "$40", VendorValueKind::Amount),
            (
                M::OtherCurrentAssets,
                "fy25",
                "$10",
                VendorValueKind::Amount,
            ),
            (M::NetFixedAssets, "fy25", "$100", VendorValueKind::Amount),
            (M::IntangibleAssets, "fy25", "$20", VendorValueKind::Amount),
            (
                M::TradeAndAccruedCurrentLiabilities,
                "fy25",
                "$50",
                VendorValueKind::Amount,
            ),
        ],
    );
    let is_stmt = make_period_statement(
        "chiaro",
        "ent-shape",
        "is",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy24").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy25").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::OperatingIncome, "fy24", "$80", VendorValueKind::Amount),
            (M::NetIncome, "fy24", "$60", VendorValueKind::Amount),
            (
                M::CommonDividendsPaid,
                "fy24",
                "$30",
                VendorValueKind::Amount,
            ),
            (M::OperatingIncome, "fy25", "$100", VendorValueKind::Amount),
            (M::NetIncome, "fy25", "$60", VendorValueKind::Amount),
            (
                M::CommonDividendsPaid,
                "fy25",
                "$30",
                VendorValueKind::Amount,
            ),
        ],
    );
    (bs, is_stmt)
}

#[test]
fn v2_wrong_temporal_shape_optional_disclosures_mask_instead_of_zeroing() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let bs_sec = VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets);
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);
    let (bs, is_stmt) = build_wrong_shape_base_statements(obs);
    let bad_def_rev = make_period_statement(
        "chiaro",
        "ent-shape-bad1",
        "bad-dr",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25").unwrap(),
            date(2025, 12, 31),
        )],
        &[(M::DeferredRevenue, "fy25", "$25", VendorValueKind::Amount)],
    );
    // Stock-as-duration: PreferredDividendsPaid mapped as an annual instant must
    // poison the 2025 annual duration and suppress cumulative_payout_ratio.
    let bad_pref = make_period_statement(
        "chiaro",
        "ent-shape-bad2",
        "bad-pref",
        obs,
        VendorPeriodicity::Annual,
        "Balance Sheet",
        bs_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25").unwrap(),
            date(2025, 12, 31),
        )],
        &[(
            M::PreferredDividendsPaid,
            "fy25",
            "$5",
            VendorValueKind::Amount,
        )],
    );
    let mut times = BTreeMap::new();
    times.insert(
        ("bs".to_owned(), "fy25".to_owned()),
        EconomicTime::instant(date(2025, 12, 31)),
    );
    times.insert(
        ("is".to_owned(), "fy24".to_owned()),
        EconomicTime::duration(date(2024, 1, 1), date(2024, 12, 31)).unwrap(),
    );
    times.insert(
        ("is".to_owned(), "fy25".to_owned()),
        EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
    );
    times.insert(
        ("bad-dr".to_owned(), "fy25".to_owned()),
        EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
    );
    times.insert(
        ("bad-pref".to_owned(), "fy25".to_owned()),
        EconomicTime::instant(date(2025, 12, 31)),
    );
    let panel = build_custom_panel(
        cutoff,
        "firm-shape",
        vec![
            ("chiaro", "ent-shape", vec![bs, is_stmt]),
            ("chiaro", "ent-shape-bad1", vec![bad_def_rev]),
            ("chiaro", "ent-shape-bad2", vec![bad_pref]),
        ],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let ext = enc.snapshots()[0].extensions();
    assert_eq!(ext.net_tangible_operating_assets_to_assets(), None);
    assert_eq!(ext.is_customer_funded_float(), None);
    assert_eq!(ext.pre_tax_ronta(), None);
    assert_eq!(ext.cumulative_payout_ratio(), None);
}

fn build_stale_cycle_statements(
    obs: KnowledgeTime,
) -> (scuro::VendorStatement, scuro::VendorStatement) {
    use CanonicalFundamentalMetric as M;
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);
    let bs_sec = VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets);
    let bs = make_period_statement(
        "chiaro",
        "ent-stale-a",
        "bs",
        obs,
        VendorPeriodicity::Annual,
        "Balance Sheet",
        bs_sec,
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy23").unwrap(), date(2023, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy24").unwrap(), date(2024, 12, 31)),
        ],
        &[
            (M::CashAssets, "fy23", "$50", VendorValueKind::Amount),
            (M::ShortTermDebt, "fy23", "$20", VendorValueKind::Amount),
            (M::LongTermDebt, "fy23", "$200", VendorValueKind::Amount),
            (M::PriorEquityClaims, "fy23", "$10", VendorValueKind::Amount),
            (M::CommonBookEquity, "fy23", "$200", VendorValueKind::Amount),
            (M::CashAssets, "fy24", "$80", VendorValueKind::Amount),
            (M::ShortTermDebt, "fy24", "$20", VendorValueKind::Amount),
            (M::LongTermDebt, "fy24", "$150", VendorValueKind::Amount),
            (M::PriorEquityClaims, "fy24", "$10", VendorValueKind::Amount),
            (M::CommonBookEquity, "fy24", "$200", VendorValueKind::Amount),
        ],
    );
    let is_a = make_period_statement(
        "chiaro",
        "ent-stale-a",
        "is-a",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy23").unwrap(), date(2023, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy24").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy25a").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::Revenue, "fy23", "$400", VendorValueKind::Amount),
            (M::OperatingIncome, "fy23", "$40", VendorValueKind::Amount),
            (
                M::FixedInterestExpense,
                "fy23",
                "$10",
                VendorValueKind::Amount,
            ),
            (M::Revenue, "fy24", "$400", VendorValueKind::Amount),
            (M::OperatingIncome, "fy24", "$80", VendorValueKind::Amount),
            (
                M::FixedInterestExpense,
                "fy24",
                "$10",
                VendorValueKind::Amount,
            ),
            (M::Revenue, "fy25a", "$400", VendorValueKind::Amount),
            (M::OperatingIncome, "fy25a", "$90", VendorValueKind::Amount),
            (
                M::FixedInterestExpense,
                "fy25a",
                "$10",
                VendorValueKind::Amount,
            ),
        ],
    );
    (bs, is_a)
}

#[test]
fn v2_ambiguous_latest_year_masks_stale_cycle_phase_and_streaks() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);
    let (bs, is_a) = build_stale_cycle_statements(obs);
    let is_b = make_period_statement(
        "chiaro",
        "ent-stale-b",
        "is-b",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25b").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::Revenue, "fy25b", "$420", VendorValueKind::Amount),
            (M::OperatingIncome, "fy25b", "$95", VendorValueKind::Amount),
        ],
    );
    let mut times = BTreeMap::new();
    for (ds, pid, t) in [
        ("bs", "fy23", EconomicTime::instant(date(2023, 12, 31))),
        ("bs", "fy24", EconomicTime::instant(date(2024, 12, 31))),
        (
            "is-a",
            "fy23",
            EconomicTime::duration(date(2023, 1, 1), date(2023, 12, 31)).unwrap(),
        ),
        (
            "is-a",
            "fy24",
            EconomicTime::duration(date(2024, 1, 1), date(2024, 12, 31)).unwrap(),
        ),
        (
            "is-a",
            "fy25a",
            EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
        ),
        (
            "is-b",
            "fy25b",
            EconomicTime::duration(date(2025, 1, 2), date(2025, 12, 31)).unwrap(),
        ),
    ] {
        times.insert((ds.to_owned(), pid.to_owned()), t);
    }
    let panel = build_custom_panel(
        cutoff,
        "firm-stale",
        vec![
            ("chiaro", "ent-stale-a", vec![bs, is_a]),
            ("chiaro", "ent-stale-b", vec![is_b]),
        ],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let ext = enc.snapshots()[0].extensions();
    assert_eq!(ext.operating_margin_vs_cycle_median(), None);
    assert_eq!(ext.rotc_vs_cycle_median(), None);
    assert_eq!(ext.consecutive_deleveraging_years(), None);
    assert_eq!(ext.consecutive_sub_1x_interest_years(), None);
}

#[test]
fn v2_invalid_payout_disclosure_in_three_year_series_suppresses_cumulative_payout() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");

    // Negative PreferredDividendsPaid in year 3 of a 3-year series must suppress
    // cumulative_payout_ratio instead of dropping year 3 and keeping 2 valid years.
    let y23 = core_industrial_rows(2023, "$50", "$100", "$400", "$200", "$80");
    let y24 = core_industrial_rows(2024, "$60", "$90", "$400", "$200", "$80");
    let mut y25 = core_industrial_rows(2025, "$70", "$80", "$400", "$200", "$80");
    y25.push(entry(M::PreferredDividendsPaid, 2025, "-$5"));
    let panel_neg = build_panel(
        cutoff,
        &[
            (
                "firm-pneg",
                "ent-pneg-23",
                vec![build_firm_statements("ent-pneg-23", "d23", obs, &y23)],
            ),
            (
                "firm-pneg",
                "ent-pneg-24",
                vec![build_firm_statements("ent-pneg-24", "d24", obs, &y24)],
            ),
            (
                "firm-pneg",
                "ent-pneg-25",
                vec![build_firm_statements("ent-pneg-25", "d25", obs, &y25)],
            ),
        ],
    );
    let enc_neg = SixHeadEncoderV2::encode(
        &FeaturePanel::extract(&panel_neg),
        &CrossSectionMetadata::new(),
    );
    assert_eq!(
        enc_neg.snapshots()[0]
            .extensions()
            .cumulative_payout_ratio(),
        None
    );
}

#[test]
fn v2_wrong_unit_issuance_in_three_year_series_suppresses_cumulative_payout() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);
    let stmt_valid = make_period_statement(
        "chiaro",
        "ent-punit-a",
        "dpunit-a",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy23").unwrap(), date(2023, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy24").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy25").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::NetIncome, "fy23", "$60", VendorValueKind::Amount),
            (
                M::CommonDividendsPaid,
                "fy23",
                "$30",
                VendorValueKind::Amount,
            ),
            (M::NetIncome, "fy24", "$60", VendorValueKind::Amount),
            (
                M::CommonDividendsPaid,
                "fy24",
                "$30",
                VendorValueKind::Amount,
            ),
            (M::NetIncome, "fy25", "$60", VendorValueKind::Amount),
            (
                M::CommonDividendsPaid,
                "fy25",
                "$30",
                VendorValueKind::Amount,
            ),
        ],
    );
    let stmt_bad_issuance = make_period_statement(
        "chiaro",
        "ent-punit-b",
        "dpunit-b",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25").unwrap(),
            date(2025, 12, 31),
        )],
        &[(
            M::NetCommonEquityIssuance,
            "fy25",
            "$1",
            VendorValueKind::PerShare,
        )],
    );
    let mut times = BTreeMap::new();
    for (pid, y) in [("fy23", 2023), ("fy24", 2024), ("fy25", 2025)] {
        times.insert(
            ("dpunit-a".to_owned(), pid.to_owned()),
            EconomicTime::duration(date(y, 1, 1), date(y, 12, 31)).unwrap(),
        );
    }
    times.insert(
        ("dpunit-b".to_owned(), "fy25".to_owned()),
        EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
    );
    let mut unit_overrides = BTreeMap::new();
    unit_overrides.insert(M::NetCommonEquityIssuance, MonetaryUnitFamily::PerShare);
    let panel_unit = build_custom_panel(
        cutoff,
        "firm-punit",
        vec![
            ("chiaro", "ent-punit-a", vec![stmt_valid]),
            ("chiaro", "ent-punit-b", vec![stmt_bad_issuance]),
        ],
        &times,
        &unit_overrides,
        PanelCollisionPolicies::default(),
    );
    let enc_unit = SixHeadEncoderV2::encode(
        &FeaturePanel::extract(&panel_unit),
        &CrossSectionMetadata::new(),
    );
    assert_eq!(
        enc_unit.snapshots()[0]
            .extensions()
            .cumulative_payout_ratio(),
        None
    );
}

#[test]
fn v2_invalid_lease_disclosure_masks_capitalized_lease_flag_in_both_directions() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");

    let mut case_a = core_industrial_rows(2025, "$100", "$50", "$400", "$200", "$80");
    case_a.extend([
        entry(M::LeaseLiabilities, 2025, "-$10"),
        entry(M::RightOfUseAssets, 2025, "$0"),
    ]);
    let mut case_b = core_industrial_rows(2025, "$100", "$50", "$400", "$200", "$80");
    case_b.extend([
        entry(M::LeaseLiabilities, 2025, "$0"),
        entry(M::RightOfUseAssets, 2025, "-$10"),
    ]);
    let panel = build_panel(
        cutoff,
        &[
            (
                "firm-lease-a",
                "ent-la",
                vec![build_firm_statements("ent-la", "dla", obs, &case_a)],
            ),
            (
                "firm-lease-b",
                "ent-lb",
                vec![build_firm_statements("ent-lb", "dlb", obs, &case_b)],
            ),
        ],
    );
    let enc =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    for (snap, lat) in enc.snapshots().iter().zip(enc.latent_states()) {
        assert_eq!(snap.extensions().has_capitalized_leases(), None);
        assert!(!lat.slots()[60].is_observed());
    }
}

#[test]
fn v2_missing_required_payout_inputs_in_three_year_series_suppress_cumulative_payout() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");

    let build_missing = |firm: &str, ent_prefix: &str, omit: M| {
        let y23 = core_industrial_rows(2023, "$50", "$100", "$400", "$200", "$80");
        let y24 = core_industrial_rows(2024, "$60", "$90", "$400", "$200", "$80");
        let mut y25 = core_industrial_rows(2025, "$70", "$80", "$400", "$200", "$80");
        y25.retain(|e| e.metric != omit);
        let e23 = format!("{ent_prefix}-23");
        let e24 = format!("{ent_prefix}-24");
        let e25 = format!("{ent_prefix}-25");
        let panel = build_panel(
            cutoff,
            &[
                (
                    firm,
                    &e23,
                    vec![build_firm_statements(&e23, "d23", obs, &y23)],
                ),
                (
                    firm,
                    &e24,
                    vec![build_firm_statements(&e24, "d24", obs, &y24)],
                ),
                (
                    firm,
                    &e25,
                    vec![build_firm_statements(&e25, "d25", obs, &y25)],
                ),
            ],
        );
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new())
    };

    for (firm, prefix, omit) in [
        ("firm-nodiv", "enodiv", M::CommonDividendsPaid),
        ("firm-noni", "enoni", M::NetIncome),
    ] {
        let enc = build_missing(firm, prefix, omit);
        assert_eq!(
            enc.snapshots()[0].extensions().cumulative_payout_ratio(),
            None
        );
        assert!(!enc.latent_states()[0].slots()[47].is_observed());
    }
}

#[test]
fn v2_invalid_cash_interest_masks_zombie_streak_even_with_valid_fixed_interest() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");

    // Negative CashInterestPaid with valid FixedInterestExpense = $10 must fail closed.
    let mut neg_rows = core_industrial_rows(2025, "$20", "$200", "$200", "$150", "$5");
    neg_rows.push(entry(M::CashInterestPaid, 2025, "-$1"));
    let panel_neg = build_panel(
        cutoff,
        &[(
            "firm-cineg",
            "ent-cineg",
            vec![build_firm_statements("ent-cineg", "d25", obs, &neg_rows)],
        )],
    );
    let enc_neg = SixHeadEncoderV2::encode(
        &FeaturePanel::extract(&panel_neg),
        &CrossSectionMetadata::new(),
    );
    assert_eq!(
        enc_neg.snapshots()[0]
            .extensions()
            .consecutive_sub_1x_interest_years(),
        None
    );
}

fn build_zombie_base_statements(
    obs: KnowledgeTime,
) -> (scuro::VendorStatement, scuro::VendorStatement) {
    use CanonicalFundamentalMetric as M;
    let bs_sec = VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets);
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);
    let balance = make_period_statement(
        "chiaro",
        "ent-base",
        "bs",
        obs,
        VendorPeriodicity::Annual,
        "Balance Sheet",
        bs_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::ShortTermDebt, "fy25", "$20", VendorValueKind::Amount),
            (M::LongTermDebt, "fy25", "$200", VendorValueKind::Amount),
        ],
    );
    let income = make_period_statement(
        "chiaro",
        "ent-base",
        "is",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::OperatingIncome, "fy25", "$5", VendorValueKind::Amount),
            (
                M::FixedInterestExpense,
                "fy25",
                "$10",
                VendorValueKind::Amount,
            ),
        ],
    );
    (balance, income)
}

#[test]
fn v2_wrong_unit_and_shape_cash_interest_mask_zombie_streak() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let bs_sec = VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets);
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);

    for (firm, is_wrong_shape) in [("firm-ciunit", false), ("firm-cishape", true)] {
        let (bs, is_stmt) = build_zombie_base_statements(obs);
        let bad_ci = make_period_statement(
            "chiaro",
            "ent-bad",
            "bad-ci",
            obs,
            VendorPeriodicity::Annual,
            if is_wrong_shape {
                "Balance Sheet"
            } else {
                "Income Statement"
            },
            if is_wrong_shape { bs_sec } else { is_sec },
            vec![VendorPeriod::annual(
                VendorPeriodId::new("fy25").unwrap(),
                date(2025, 12, 31),
            )],
            &[(
                M::CashInterestPaid,
                "fy25",
                "$15",
                if is_wrong_shape {
                    VendorValueKind::Amount
                } else {
                    VendorValueKind::PerShare
                },
            )],
        );
        let mut times = BTreeMap::new();
        times.insert(
            ("bs".to_owned(), "fy25".to_owned()),
            EconomicTime::instant(date(2025, 12, 31)),
        );
        times.insert(
            ("is".to_owned(), "fy25".to_owned()),
            EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
        );
        times.insert(
            ("bad-ci".to_owned(), "fy25".to_owned()),
            if is_wrong_shape {
                EconomicTime::instant(date(2025, 12, 31))
            } else {
                EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap()
            },
        );
        let mut units = BTreeMap::new();
        if !is_wrong_shape {
            units.insert(M::CashInterestPaid, MonetaryUnitFamily::PerShare);
        }
        let panel = build_custom_panel(
            cutoff,
            firm,
            vec![
                ("chiaro", "ent-base", vec![bs, is_stmt]),
                ("chiaro", "ent-bad", vec![bad_ci]),
            ],
            &times,
            &units,
            PanelCollisionPolicies::default(),
        );
        let enc =
            SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
        assert_eq!(
            enc.snapshots()[0]
                .extensions()
                .consecutive_sub_1x_interest_years(),
            None,
            "{firm}"
        );
    }
}

#[test]
fn v2_omitted_amortization_matches_explicit_zero_in_ebit_reconstruction() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");

    let build_recon = |firm: &str, ent: &str, amort_val: Option<&'static str>| {
        let mut rows = Vec::new();
        for (y, opex) in [(2023_u16, "$280"), (2024_u16, "$260"), (2025_u16, "$240")] {
            let mut yr = core_industrial_rows(y, "$80", "$100", "$400", "$200", "$0");
            yr.retain(|e| e.metric != M::OperatingIncome);
            yr.push(entry(M::CashOperatingExpenses, y, opex));
            if let Some(v) = amort_val {
                yr.push(entry(M::IntangibleAmortization, y, v));
            }
            rows.extend(yr);
        }
        let panel = build_panel(
            cutoff,
            &[(firm, ent, vec![build_firm_statements(ent, "d", obs, &rows)])],
        );
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new())
    };

    let enc_omitted = build_recon("firm-a", "ent-a", None);
    let enc_zero = build_recon("firm-a", "ent-a", Some("$0"));
    let enc_invalid = build_recon("firm-a", "ent-a", Some("-$5"));

    let e_om = enc_omitted.snapshots()[0].extensions();
    let e_zr = enc_zero.snapshots()[0].extensions();
    let e_iv = enc_invalid.snapshots()[0].extensions();
    assert!(e_om.operating_leverage_ratio().is_some());
    assert!(e_om.pre_tax_ronta().is_some());
    assert!(e_om.ebitda_less_capex_to_gross_debt().is_some());
    assert!(e_om.operating_margin_vs_cycle_median().is_some());
    assert_eq!(
        e_om.operating_leverage_ratio(),
        e_zr.operating_leverage_ratio()
    );
    assert_eq!(e_om.pre_tax_ronta(), e_zr.pre_tax_ronta());
    assert_eq!(
        e_om.ebitda_less_capex_to_gross_debt(),
        e_zr.ebitda_less_capex_to_gross_debt()
    );
    assert_eq!(
        e_om.operating_margin_vs_cycle_median(),
        e_zr.operating_margin_vs_cycle_median()
    );
    assert_eq!(e_iv.operating_leverage_ratio(), None);
    assert_eq!(e_iv.pre_tax_ronta(), None);
    assert_eq!(e_iv.ebitda_less_capex_to_gross_debt(), None);
    assert_eq!(e_iv.operating_margin_vs_cycle_median(), None);
}

#[test]
fn v2_many_distinct_wrong_shape_duration_dates_propagate_efficiently() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let bs_sec = VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets);
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);

    let mut is_periods = Vec::new();
    let mut bs_periods = Vec::new();
    let mut is_rows_owned: Vec<(M, String, &'static str, VendorValueKind)> = Vec::new();
    let mut bs_rows_owned: Vec<(M, String, &'static str, VendorValueKind)> = Vec::new();
    let mut times = BTreeMap::new();
    for year in 1966_u16..=2025_u16 {
        let pid = format!("fy{year}");
        is_periods.push(VendorPeriod::annual(
            VendorPeriodId::new(&pid).unwrap(),
            date(year, 12, 31),
        ));
        bs_periods.push(VendorPeriod::annual(
            VendorPeriodId::new(&pid).unwrap(),
            date(year, 12, 31),
        ));
        is_rows_owned.push((M::NetIncome, pid.clone(), "$60", VendorValueKind::Amount));
        is_rows_owned.push((
            M::CommonDividendsPaid,
            pid.clone(),
            "$30",
            VendorValueKind::Amount,
        ));
        bs_rows_owned.push((
            M::PreferredDividendsPaid,
            pid.clone(),
            "$5",
            VendorValueKind::Amount,
        ));
        times.insert(
            ("is-many".to_owned(), pid.clone()),
            EconomicTime::duration(date(year, 1, 1), date(year, 12, 31)).unwrap(),
        );
        times.insert(
            ("bs-many".to_owned(), pid),
            EconomicTime::instant(date(year, 12, 31)),
        );
    }
    let is_rows: Vec<(M, &str, &str, VendorValueKind)> = is_rows_owned
        .iter()
        .map(|(m, p, v, k)| (*m, p.as_str(), *v, *k))
        .collect();
    let bs_rows: Vec<(M, &str, &str, VendorValueKind)> = bs_rows_owned
        .iter()
        .map(|(m, p, v, k)| (*m, p.as_str(), *v, *k))
        .collect();
    let income_stmt = make_period_statement(
        "chiaro",
        "ent-many-a",
        "is-many",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        is_periods,
        &is_rows,
    );
    let balance_stmt = make_period_statement(
        "chiaro",
        "ent-many-b",
        "bs-many",
        obs,
        VendorPeriodicity::Annual,
        "Balance Sheet",
        bs_sec,
        bs_periods,
        &bs_rows,
    );
    let panel = build_custom_panel(
        cutoff,
        "firm-many",
        vec![
            ("chiaro", "ent-many-a", vec![income_stmt]),
            ("chiaro", "ent-many-b", vec![balance_stmt]),
        ],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc =
        SixHeadEncoderV2::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    assert_eq!(
        enc.snapshots()[0].extensions().cumulative_payout_ratio(),
        None
    );
}

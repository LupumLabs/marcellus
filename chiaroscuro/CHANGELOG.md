# Changelog

All notable changes to the `chiaroscuro` workspace are documented in this file.

## [0.14.0]

### Verified *Security Analysis* Kernels and Lean 4 Mechanization (`scuro-kernel`, `scuro`, `proofs/security-analysis`)

- Added `scuro-kernel`, a `#![no_std]`, zero-dependency, `forbid(unsafe_code)`
  crate providing 54 exact integer and rational accounting modules (`wide` plus
  53 Graham & Dodd *Security Analysis* domain kernels).
- Wired all 53 domain kernels into `scuro::accounting` via `kernel_bridge.rs`
  with automatic exact `BigInt` fallbacks for arbitrary-scale decimals and
  lossy-decimal rejection at JSON deserialization boundaries.
- Added the reproducible `proofs/security-analysis/` Lean 4 (`v4.31.0`) proof
  package extracted directly from production `scuro-kernel` Rust sources via
  pinned Charon (`0.1.232`) and Aeneas (`daa85d7e`):
  - 94 `--start-from` extraction entrypoints, 412 required local LLBC
    functions, 589 generated Lean definitions, 255 generated Lean types, and
    113 pinned production input files.
  - 427 audited machine-checked theorems across 54 proof submodules plus root
    `SecurityAnalysis.lean`, with zero `sorry`, zero local stdlib bridges, and
    `AxiomAudit.lean` enforcing axiom closure strictly within
    `{propext, Classical.choice, Quot.sound}`.
  - Coverage spans senior waterfalls and qualitative deficits, three-tier
    tangible asset floors, split/anti-dilution adjustments, corporate
    pyramiding, clean-surplus articulation, unconsolidated subsidiaries,
    income bonds, participating preferred allocations, indenture and
    collateral-margin covenants, additional-bonds capacity, multi-year bond
    coverage, reserve smoothing, depreciation normalization, capitalization
    leverage, lease coverage, nonrecurrent-item audits, working capital and
    WC conversion, debt discount, warrant and restricted-share dilution,
    dividend policy, wasting-asset depletion and sinking funds, debt maturity
    walls, income-source operating leverage, earnings record stability,
    book-tax divergence, effective par, financing costs, segment durability,
    property-lien coverage, repurchase allocation, TTM alignment, guaranteed
    obligations, senior maximum valuation, sinking-fund retirement, inventory
    valuation, idle-plant abandonment, operating-ratio safety, sliding-scale
    conversion, deferred charges, balance-sheet earnings proof, stock-dividend
    and circular-dividend artifices, intangible and leasehold-appreciation
    artifices, long-range capital productivity, contractual earnings ceilings
    (Interborough 1917/1928), Form I/II maintenance adequacy and gaming
    invariance, and redundant-cash distribution asymmetry (White Motor 1931,
    Westmoreland Coal, Northern Pipe Line).

### Strictly Price-Free Fundamental Core (`scuro`)

- Implemented bitemporal point-in-time knowledge cutoffs, XBRL/DTS instance
  ingestion, unit-checked arithmetic (`UnitExpr`), corporate-action share
  roll-forwards, OCI reclassification, EPS derivation, and a bitemporal firm
  lifecycle and survivorship registry.
- Added `FxNormalizationProfile` and `NormalizedPanel::try_new_fx` for
  cutoff-pure multi-currency translation with boxed, amount-redacting
  `NormalizedFxProvenance` and exact `FxRate` deserialization.
- Added three-statement zero-plug articulation (intangible roll-forwards, debt
  schedules, indirect OCF reconciliation) and credit maturity / refinancing wall
  models.
- Added Geoff Gannon and Verdad-inspired domain models: bank and insurer
  normalization, cost of growth, cash conversion, net-net survival, customer
  retention economics, concentration fragility, revenue drawdowns, corporate
  structure layering, operating capital, tax normalization, and deleveraging.

### Six-Head Causal Encoder (`clero`)

- Implemented the Burn `0.21.0` `SixHeadEncoder` (Structure, Flow, Near-Horizon,
  Cycle, Cross-Section, Regime) generic over `Backend`, with configurable
  residual fusion, head ablation, and peer attention.
- Added v2 corporate-structure, float, deleveraging, and cycle-phase encoding
  plus cutoff-pure Gannon quality, overearning, cash-conversion, PTRONCA, and
  buyback audit features.

### Constrained Probabilistic Decoder and CRN Stress Engine (`claro`)

- Implemented exact double-entry `AdmissiblePeriodTransition` and
  `FundamentalTrajectory` types that satisfy balance-sheet, cash, and equity
  articulation identities by construction.
- Added `CorporateDynamicsModel` featuring operating leverage, sticky fixed
  costs, dynamic working capital, NOL tax shields, multi-tranche
  `DebtRolloverSchedule`, deferred-revenue customer float, market saturation
  runway, expensed growth customer acquisition, intangible/lease/buyback
  extensions, cumulative preferred dividend stoppers, and Markov macro credit
  regimes.
- Added `FundamentalStressSuite` for paired Common-Random-Numbers (CRN)
  counterfactual stress testing over both parameter scenarios and full
  extended models.
- Added Burn `0.21.0` `NeuralTransitionDecoder` (logit-normal probabilistic
  decoder), `WalkForwardTrainer`, multi-step sequence training, batch panel
  evaluation, insolvency calibration diagnostics, cutoff-pure panel hydration
  (including multi-currency FX panels), enterprise/bank/insurer/normalized-margin
  valuation lenses, and Gannon per-share compounding audits.
- Added a deterministic, zero-network runnable showcase example at
  `crates/claro/examples/release_showcase.rs`.

### Packaging, Tooling, and Verification

- Unified `v0.14.0` workspace metadata across all four crates (`readme`,
  `keywords`, `categories`, MSRV `1.92`, Rust edition `2024`, versioned
  internal path dependencies) with crate-level documentation on `scuro-kernel`.
- Enforced workspace-wide `unsafe_code = "forbid"`, zero Cargo manifest
  warnings, zero pedantic Clippy warnings across all targets, and zero rustdoc
  warnings.

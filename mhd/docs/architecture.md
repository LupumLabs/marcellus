# MHD Architecture and Migration Blueprint

This document sets the architectural direction for `mhd` as a multi-regime,
formally-backed magnetohydrodynamics engine inside the `marcellus` ecosystem
(AGPL-3.0-only) and its shared `hce` protocol crate in the `issy` workspace
(`MIT OR Apache-2.0`).

## Design Goals

1. **Multi-regime flexibility without a monolithic solver trait.** Support Hall
   constrained-transport (astrophysical and plasma regimes), resistive CT,
   two-fluid/Biermann battery, and quasi-static liquid-metal MHD as concrete
   models sharing discrete geometric operators and a thin stepping protocol.
2. **Coarse crate boundaries (no n+1 crate explosion).** Separate trusted
   verification kernels, fast simulation runtimes, and certificate producers
   cleanly, without creating one Cargo crate per physics domain. Keep witness
   generation untrusted wherever Tier 1 re-verifies the physical equation from
   scratch (such as `verify_midpoint`); where a Tier 1 checker verifies scalar
   inequalities and linkage over producer-supplied physical premises (such as
   Phase 0 `BranchVerifier`), surface the receipt explicitly as conditional on
   those premises and require independent premise validation for an
   authoritative branch claim.
3. **Closed producer-to-checker loops.** Every Tier-1 exact checker should have
   a runnable Tier-2 simulator and push-button certificate producer in the root
   `mhd` crate that exercises it end-to-end without hand-built witnesses.
4. **First-class Bevy CAD (`marcellus` / `marceline`), agentic, and RL ergonomics.**
   Long-lived states and receipts are `'static`, snapshots are cheap and
   deterministic, inner solver loops avoid heap allocations, and problem specs
   are declarative and diffable.

---

## Target Ecosystem Topology

### Shared Protocol Layer (`hce` in `../issy/hce`, `MIT OR Apache-2.0`)

The sibling `issy` workspace already provides the permissively licensed,
zero-dependency `#![no_std]` `hce` crate (with optional `alloc` feature),
unifying the ownership, budget, verdict, canonical framing, exact binary64
accumulation, and simulation entry-point interfaces across engines:

- **Ownership:** `Owner<S>`, `Prepared<S, C>`, `CommitReceipt`, `CancelReceipt`,
  `OwnerCounters`, `BuildError`, `PrepareError` (prepare inspects `&S`; commit
  installs atomically; drop cancels and retains billed work, provided `S`
  performs no side effects through `&S` and `prepare` leaves committed state and
  any shared mutable handles reachable from it untouched).
- **Verdicts:** `Verdict<C, W, I, R>` (`Certified`, `Refuted`, `Inconclusive`,
  `Refused`) and `Checked<C, W, I, R>` separating mathematical settlement from
  schema or budget refusal.
- **Resource accounting:** `WorkBudget`, `WorkUsage`, `WorkMeter`, `WorkCharge`,
  `WorkResource`, and `BudgetExceeded`.
- **Canonical framing:** `CanonicalId`, `FixedCanonicalId`, `FrameWriter`,
  `FixedFrameWriter`, `FrameReader`, `FrameSink`, and `FrameError` (replacing
  ad-hoc `u64` digests across certificate modules).
- **Exact binary64 accumulation:** `hce::ExactSum64` (68-limb superaccumulator
  representing exact sums and exact products of two binary64 operands) is the
  shared accumulation primitive for pure sum and dot-product paths that do not
  require post-accumulation scaling (such as `HallCt` diagnostics and future
  unscaled reductions). Because `ExactSum64` keeps its limbs private and does
  not yet expose exact limb export or post-accumulation multiplication by a
  binary64 timestep, `mhd::energy`, `mhd::energy::electromagnetic`, and
  `mhd::binary64` retain `BigInt` accumulation, exact scaling, and single
  nearest-even rational rounding wherever exact post-accumulation timestep
  scaling or non-dyadic mass division determines step acceptance, until `hce`
  exposes equivalent arithmetic or exact export. The compact 34-word accumulator
  with a two-word fast path in `max/src/sum.rs` remains a separate optional
  summation optimization.
- **Simulation, observation, cancellation, and diagnostics (`hce::simulation`):**
  - Published traits and types: `SimulationModel` (including its `Control`
    associated type passed to `prepare_step`, instantiated by model-specific
    controls such as body forces, edge EMFs, and electrode drives),
    `CertifiedObserver`, `PreparedStep`, `StepOutput`, `AdvanceReceipt`,
    `CancellationToken`, `FlagCancellation`, `NeverCancelled`,
    `DiagnosticMetric`, `DiagnosticError`, `Interval64`, and `IntervalError`
    (replacing `navier::cartesian::Stokes3Cancellation` leaking into `mhd`'s
    public API).
  - Proposed extensions layered on top of `hce::simulation`: declarative
    `Spec` -> compiled `Arc<Model>` -> `'static` cloneable `State`, and
    contiguous read-only `FieldView` descriptors for Bevy GPU upload and RL
    observations, isolated from solver internals and I/O.

### Proposed Coarse Workspace Layout for `mhd` (AGPL-3.0-only)

`mhd` is currently a single-crate Cargo package. Informed by neighboring crate
boundaries (such as `navier-arith` and `navier-action` in `navier`, and planned
leaf-kernel extraction in `max`), Phase 1 proposes converting `mhd` into a
coarse three-tier Cargo workspace rather than creating one crate per physics
domain or duplicating a standalone `mhd-core` protocol crate:

| Tier | Crate | Responsibility | Dependencies / Constraints |
| :--- | :--- | :--- | :--- |
| Tier 0 | `crates/mhd-kernels` | Pure Aeneas-extractable leaf kernels (`transfer_kernel`, arithmetic/exact leaves, replay leaf kernels) | `#![no_std]`, `#![forbid(unsafe_code)]`, zero external dependencies; direct whole-crate Charon/Aeneas extraction under unified `capture.toml` |
| Tier 1 | `crates/mhd-cert` | Exact domain checkers moved out of `signed_current_replay`, organized by physics domain (`quasi_static`, `wall_circuit`, `ct_induction`, `hall_helicity`), with unified `Shape`/`Grid` and exact rational/interval types | `#![forbid(unsafe_code)]`, depends on `mhd-kernels` (and `hce` once wired), zero `f64`, zero `navier`/`max`; single-fixture harnesses (`restart_observation`, `hall_exchange`) moved out of the public library API |
| Tier 2 | `mhd` (root) | Fast, deterministic, I/O-free multi-model runtime (`hall_ct`, `periodic` quasi-static, future `resistive_ct` and coupled fluid-Hall) plus push-button certificate producers (untrusted witness generators for self-contained Tier 1 replays, and conditional premise producers where Tier 1 checks scalar inequalities and linkage pending independent premise validation) and binary64 operand binders bridging live runs into `mhd-cert` | Thin local adapter boundary for receipts, cancellation, and opaque IDs ready to adopt `hce` `Owner` / `WorkBudget` / `Verdict` / `CanonicalId` / `SimulationModel` / `CertifiedObserver` / `FlagCancellation`. Because `hce::WorkBudget` caps three independent dimensions (`max_read_words`, `max_rounds`, `max_actions`) rather than a single scalar operation limit, Phase 2 adopts `WorkBudget`/`WorkMeter` with explicit per-dimension charging rules on the `hce::SimulationModel` entry points while keeping existing single-scalar `StepBudget` and `HallCtBudget` admission semantics intact on legacy entry points until retirement. Because `hce::SimulationModel::prepare_step` takes `&self` and `&State` without a `&mut Workspace` parameter, the Phase 2 `hce` model adapter either checks out reusable `HallCtWorkspace` scratch from an adapter-owned pool disjoint from `State` (falling back to fresh allocation under contention, leaving committed `State` and all handles reachable from it untouched) or coordinates an upstream `Workspace` associated-type extension in `issy/hce` before removing local workspace-taking entry points |

Do **not** create a standalone `mhd-core` protocol crate. Keep `mhd`'s local
budget, receipt, and ID framing behind a thin adapter boundary so adoption of
the shared `hce` crate introduces explicit, well-defined adapters without
duplicating protocol infrastructure.

---

## Current Repository Inventory

### Rust Modules (`src/`)

| Current Path | Lines | Current Role | Target Tier / Module |
| :--- | ---: | :--- | :--- |
| `src/periodic.rs`, `src/periodic/receipt.rs` | 1,279 | Periodic quasi-static Stokes-MHD runtime | Tier 2: `mhd::quasi_static` (evolve to `'static` `Arc<Model>`, workspace reuse, spatially varying `B`, forcing) |
| `src/energy.rs`, `src/energy/electromagnetic.rs` | 537 | Exact binary64 energy/work closure | Tier 2: conservative float fast-path filter with exact `BigInt` fallback preserving exact post-accumulation timestep scaling and acceptance thresholds (migrating to `hce::ExactSum64` only once `hce` exposes exact scaling or export) |
| `src/transfer.rs`, `src/transfer_kernel.rs` | 279 | 4-point velocity gather & Lorentz scatter (`TransverseSlots.lean` capture) | `transfer_kernel` -> Tier 0 (`mhd-kernels`); `transfer` -> Tier 2 (`mhd::quasi_static`) |
| `src/binary64.rs` | 107 | Exact `f64` word decoding, scaling, and nearest-even rational rounding | Retain exact scaling, post-accumulation timestep products, and nearest-even rational rounding; use `hce::ExactSum64` on unscaled sum/dot-product paths |
| `src/error.rs` | 102 | Top-level `PeriodicMhd3` error enum | Tier 2: per-regime domain errors + thin adapter for `hce` budget/cancellation types |
| `src/signed_current_replay.rs`, `kernel.rs` | 493 | Basic signed current/heat replay (`SignedCurrentReplay.lean`) | Tier 0 (`mhd-kernels`) + Tier 1 (`mhd-cert::quasi_static::current`) |
| `src/signed_current_replay/midpoint*` | 844 | Accepted-step midpoint heat replay (`MidpointReplay.lean`) | Tier 0 (`mhd-kernels`) + Tier 1 (`mhd-cert::quasi_static::midpoint`, exposing a checked exact-integer constructor over `MidpointUnits` and `MidpointFace` words) + Tier 2 binary64 binder preserving `mhd::StepReceipt::midpoint_replay` without introducing `f64` into Tier 1 |
| `src/signed_current_replay/exterior*` | 2,473 | Sparse exterior-flow regional heat bounds | Tier 1: `mhd-cert::quasi_static::exterior` (exact rational core, retiring `Rational::from_f64` from Tier 1 as an explicit Phase 1 API cleanup and placing binary64 conversion at the Tier 2 boundary) |
| `src/signed_current_replay/dyadic_obstruction*` | 776 | Modular circulation obstruction (`DyadicObstructionReplay.lean`) | Tier 0 (`mhd-kernels`) + Tier 1 (`mhd-cert::wall_circuit::dyadic`) |
| `src/signed_current_replay/wall_ledger*` | 1,465 | Fluid-wall graph interval electrical ledger | Tier 1: `mhd-cert::wall_circuit::wall_ledger` |
| `src/signed_current_replay/hall*` | 762 | Collocated periodic Hall tangent (`HallReplay.lean`) | Tier 0 (`mhd-kernels`) + Tier 1 (`mhd-cert::ct_induction::collocated_hall`) |
| `src/signed_current_replay/native_ct.rs`, `kernel.rs` | 779 | Staggered CT tangent and work replay (`NativeCtReplay.lean`) | Tier 0 (`mhd-kernels`) + Tier 1 (`mhd-cert::ct_induction::tangent`) |
| `src/signed_current_replay/native_ct/battery*` | 594 | Biermann electron-pressure battery (`BatteryReplay.lean`) | Tier 0 (`mhd-kernels`) + Tier 1 (`mhd-cert::ct_induction::battery`) |
| `src/signed_current_replay/native_ct/flux_transport*` | 508 | Whole-cell flux-label transport (`FluxTransportReplay.lean`) | Tier 0 (`mhd-kernels`) + Tier 1 (`mhd-cert::ct_induction::flux_transport`) |
| `src/signed_current_replay/native_ct/helicity.rs`, `ledger`, `midpoint`, `remap`, `terminal`, `branch`, `ode_bridge` | ~11,500 | Guide-flux helicity, streaming terminal comparison, anchored midpoint branch continuation, ODE bridge | Tier 0 (`mhd-kernels`) + Tier 1 (`mhd-cert::hall_helicity`) |
| `src/signed_current_replay/native_ct/hall_exchange*` | 362 | 6-layer hardcoded strip Hall exchange fixture | Non-public test/research harness |
| `src/signed_current_replay/restart_observation*` | 532 | 3-coordinate analog restart fixture (`RestartObservationReplay.lean`) | Non-public test/research harness |

### Lean Proofs (`proofs/`)

The Lean modules in `proofs/Mhd/` fall into three distinct bands across the
current Lake subprojects (`proofs/`, `proofs/replay-check/`,
`proofs/helicity-replay-check/`, `proofs/pressure-check/`,
`proofs/restart-replay-check/`):

1. **Extracted kernels:** [capture.toml](../proofs/capture.toml) lists the Rust
   entry points and their generated Lean modules. [Verification suites](../proofs/verify.toml)
   check these captures and build mathematical correspondence proofs where available.
   The critical-endpoint capture is a standalone build target. A successful extraction
   alone does not prove the corresponding mathematical claim.
2. **Proved Pure Mathematics (reference theory):**
   `Energy`, `CompatibleInductionBand`, `CoupledWallReduction`, `HallAdjoint`,
   `HallGuide*`, `HallJacobi`, `HallPoisson*`, `HallMidpoint*`, etc.
3. **Consolidation Target (Phase 1):**
   Phase 1 reconciles the split Lake subprojects into tiered Lake targets and
   retargets the capture manifest to `crates/mhd-kernels`. Preserve the
   [verification inventory](../proofs/README.md#verify) during the migration.

---

## Phased Migration Plan

### Phase 0: Close the Hall-CT Vertical Slice (Additive, Non-Disruptive)
- Implement `mhd::hall_ct` as a runnable, `'static`, zero-inner-allocation
  periodic staggered Constrained-Transport Hall-MHD simulator using the exact
  skew-symmetric staggered Hall operator verified in Lean (whose exact midpoint
  checker stores spatially edge-integrated midpoint EMF numerators over the
  `2048 V^3` denominator defined by `helicity::Grid::emf_denominator` and
  `MidpointReceipt::emf_numerators`, before multiplication by the timestep in
  the Faraday check).
- Expose `HallCtSpec`, `Arc<HallCtModel>`, `HallCtState` (with `snapshot` /
  `restore`), `HallCtWorkspace`, `HallCtBudget` + atomic `CancelToken`, linear
  `prepare` / `commit` / drop-rollback (where `prepare` writes only into
  `HallCtWorkspace` and leaves committed `HallCtState` and any shared mutable
  data untouched so dropping `PreparedHallStep` is an exact no-op rollback),
  `HallCtControl`, `HallCtDiagnostics`, and Bevy/RL-ready `HallCtFieldView`.
  Matching `hce::simulation`, `prepare` checks `CancelToken` on entry before
  starting or billing the attempt (rejecting an already-cancelled token with
  zero charged work), polls `CancelToken` during iteration, and retains charged
  work whenever cancellation is observed after preparation begins. In the split
  `prepare` / `commit` flow, the caller (or a combined `step` helper) owns the
  final cancellation poll immediately before `commit`; that poll is the commit
  cutoff, and observing cancellation discards the candidate by dropping
  `PreparedHallStep` while retaining charged work.
- Implement push-button certification (`mhd::hall_ct::certify`) targeting the
  existing `mhd::signed_current_replay::native_ct::helicity` entry points (prior
  to the Phase 1 crate split):
  - **Floating-point branch certification** via
    `signed_current_replay::native_ct::helicity::branch::BranchVerifier`:
    `BranchVerifier::anchor` accepts caller-supplied scalar anchor bounds and
    `push_slab` / `push_quadratic_slab` accepts scalar slab evidence; the
    verifier checks scalar arithmetic inequalities and adjacent-slab linkage
    (ticks, identifiers, and seam bounds) while relying on the caller to
    establish the physical bounds and within-slab center-curve continuity.
    Phase 0 branch certification admits only unforced pure-Hall steps
    (`resistivity == 0` and absent/zero external EMF in `HallCtControl`),
    returning a typed `HallCtError` refusal for any resistive model or nonzero
    external control that the pure-Hall checker cannot represent. The Phase 0
    Hall-CT producer returns a producer-level receipt that records the
    canonical model, zero-control condition, initial state, timestep, and
    returned state bindings alongside the `BranchVerifier` chain (using
    `SubjectId` and `CenterId` as `u64` chain and seam identifiers within that
    receipt, with timestep tracked via slab ticks and requiring exact
    mathematical equality between `final_tick / step_den` and the binary64
    timestep used by the live solver, returning a typed `HallCtError` refusal
    whenever that timestep is not exactly representable in `u64 / NonZeroU64`),
    establishes the `h = 0` physical anchor premise directly from the bound
    initial fluctuation `z_0 = initial_state - g` (setting the `h = 0` chart
    center to enclose the initial fluctuation coordinate `x_0` satisfying
    `P x_0 = z_0` under the declared chart isomorphism `P`, computing an
    outward initial-coordinate error bound `anchor_error_num` and positive
    anchor radius against `x_0`, and refusing whenever the anchor premise
    cannot be established), verifies the terminal midpoint relationship against
    the returned live state, constructs an explicit continuous center curve in
    chart coordinates over each closed timestep slab `[h_lo, h_hi]` across the
    partition of `[0, h]` (starting at the anchored initial-fluctuation center
    on the first slab, ending at the live midpoint fluctuation center on the
    final slab, and defining intermediate knot endpoints at each internal seam
    tick with an explicit certified seam gap `seam_center_gap_num`), establishes
    conservative slab-wide uniform residual, tube derivative, and seam bounds
    across each slab curve together with an outward bound
    `endpoint_residual_num` on the pointwise preconditioned residual at each
    slab endpoint tied to the exact center named by `end_center` (allowing the
    verified slab-wide residual bound `beta_num` as a conservative upper
    bound), establishes an outward bound
    `C_P = lift_num / lift_den` on the operator norm of the chart-to-physical
    lift from the declared chart norm into physical Euclidean `l2` (such as
    `ceil(sqrt(3 * sites))` for the identity chart from infinity norm to `l2`),
    and pairs the chosen receipt error numerator strictly with its own
    `CenterId` and full physical midpoint `m_cert = g + P x_cert` (where
    `x_cert` is the chart fluctuation vector bound to that `CenterId`, `P` is
    the declared linear chart lift, and `g` is the step's constant guide flux,
    so `m_cert`, `initial_state`, and `returned_state` all share the same full
    physical field representation for both slab and attached-point receipts):
    either `SlabReceipt::endpoint_physical_error` with
    `BranchVerifier::frontier_center()`, or
    `AttachedPointReceipt::point_physical_error()` with
    `AttachedPointReceipt::point_center()` when the producer additionally
    establishes the point-attachment premises (`point_coord_error_num`,
    `point_uniqueness_radius_num`, and `center_gap_num`) for the same subject,
    declared chart norm, and terminal tick (falling back to the certified slab
    endpoint bound whenever those point-attachment premises cannot be
    established). It then reports a conservative physical Euclidean `l2`
    endpoint error bound for the returned live state in common
    `BranchScale::coord_den` units by outward-encoding (ceiling) the physical
    Euclidean `l2` mismatch between the returned state and
    `2 * m_cert - initial_state` (including IEEE-754 formation rounding) into
    `BranchScale::coord_den` integer units, adding that integer mismatch via
    checked arithmetic to the corresponding checked numerator (which already
    encodes `2 * C_P` times the chart coordinate error in
    `BranchScale::coord_den` units under that physical Euclidean `l2` lift),
    and decoding that integer sum outward to `f64` (never adding an unscaled
    physical mismatch to a scaled integer numerator), surfaces the resulting
    certificate explicitly as conditional on those simulator-supplied anchor,
    within-slab center-curve continuity, lift, slab, and (when attached)
    point-attachment premises, and returns a typed `HallCtError` refusal
    whenever the unforced pure-Hall precondition, exact timestep
    representation, anchor premise, lift bound, slab-wide bounds, endpoint
    binding, contraction margins, or fixed-width integer bounds cannot be
    established. Adding a sealed authoritative premise wrapper for
    `BranchVerifier` (going beyond `ode_bridge`'s public-field records, which
    rely on an independently verified caller channel) is a proposed follow-up.
  - **Exact integer midpoint replay** via
    `signed_current_replay::native_ct::helicity::verify_midpoint`:
    admits only unforced pure-Hall steps (`resistivity == 0` and absent/zero
    external EMF in `HallCtControl`). The Tier 2 binder establishes exact
    equality in declared units between the live model/step and every replay
    input (grid extents and integer spacings, guide flux, per-cell `i16` Hall
    coefficient samples, before/after `i16` endpoint fluxes, and bounded
    rational `helicity::Duration` `NonZeroU16 / NonZeroU16` strictly equal to
    the live binary64 timestep), binds those inputs into the producer receipt,
    and additionally requires exact `i16` edge potentials on both endpoints,
    exact `GuideHistory` (`i128` numerator in sixteenths) bound at the before
    endpoint to either zero at the run's origin (`step == 0`) or the terminal
    `GuideHistory` of an immediately preceding verified receipt from the same
    origin-anchored run whose terminal checkpoint matches the current step's
    before checkpoint (refusing whenever that run-chained origin binding is
    missing, mismatched, or overflows `i128`), exact spatially edge-integrated Hall EMF assembly over the `2048 V^3` denominator, exact
    Faraday equality (applying the timestep separately), and the exact history
    update. Live steps that do not satisfy all of these preconditions
    (including nonzero resistivity, external controls, missing history-origin
    binding, or any live model, endpoint, or duration value lacking exact
    correspondence in the checker's integer/rational format) return a typed
    refusal instead of rounding floating-point state, parameters, or duration
    into an exact receipt.
  - **Continuous ODE bridge** (`signed_current_replay::native_ct::helicity::ode_bridge`):
    initialized from an independently verified `OdeChainCertification`, then
    consumes independently verified `SlabCertification` and
    `EndpointCertification` records once continuous Hermite/Bernstein producers
    are wired. Whenever any required authoritative premise is unavailable, the
    adapter must refuse ODE bridge certification (any uncertified simulator-only
    estimate must use a distinct diagnostic type, never an `OdeExchangeReceipt`).
- Ship `examples/hall_whistler.rs` demonstrating whistler-wave propagation,
  `div B` and discrete magnetic energy drift reported against configured solver
  tolerances (reserving exact magnetic energy conservation for steps satisfying
  the exact midpoint EMF and Faraday identities), and push-button conditional
  Tier-1 branch certification, updating the root `Cargo.toml` `package.include`
  allowlist to include `examples/hall_whistler.rs` (and any required inputs)
  and verifying inclusion with `cargo package --list`.

### Phase 1: Reconcile Proof Targets and Extract `mhd-kernels` + `mhd-cert`
- Convert the repository into the proposed three-tier Cargo workspace
  (`crates/mhd-kernels`, `crates/mhd-cert`, root `mhd`) in the `0.2.0`
  pre-1.0 breaking release, with an explicit semver and crates.io release
  contract for downstream crates (including registry users of `mhd = "0.1"`):
  - **Registry publication order:** declare both workspace `path` and
    registry-resolvable `version` constraints for `mhd-kernels` and `mhd-cert`,
    and publish `mhd-kernels` then `mhd-cert` before publishing `mhd` `0.2.0`.
    Downstream consumers that only verify certificates add `mhd-cert` directly
    to `Cargo.toml` starting with `0.2.0` (and before upgrading to `mhd`
    `0.3.0`).
  - **Deprecated compatibility wrappers (`0.2.0`, removed in `0.3.0`):**
    retain thin `#[deprecated]` modules under `mhd::signed_current_replay`
    (root replay, `midpoint` exact-integer checker alongside
    `mhd::StepReceipt::midpoint_replay` in Tier 2, `exterior` exact rational
    checker, `dyadic_obstruction`, `wall_ledger`, `hall`, and
    `native_ct::{battery, flux_transport, helicity}` plus the `native_ct`
    tangent checker) wrapping the shared `mhd-cert` internals so legacy
    per-module constructor and error signatures (such as
    `hall::Shape::new -> Result<_, HallError>` vs
    `native_ct::Shape::new -> Result<_, NativeCtError>`) remain intact through
    `0.2.0` (except for the explicit `0.2.0` removals listed below, including
    `mhd::signed_current_replay::exterior::Rational::from_f64`) while
    deprecation notices direct callers to add `mhd-cert` directly and migrate
    to `mhd_cert::{quasi_static, wall_circuit, ct_induction, hall_helicity}`.
    Remove the deprecated `mhd::signed_current_replay` compatibility layer in
    the subsequent breaking release (`0.3.0`). The retained Tier 2 accepted-step
    binder `mhd::StepReceipt::midpoint_replay` remains public in `0.2.0` and
    `0.3.0`, taking `(current_exponent: i16, limits: mhd_cert::quasi_static::ReplayLimits)`
    (with `current_exponent` continuing to select the exact current unit
    `2^current_exponent` amperes) and returning
    `Result<mhd_cert::quasi_static::midpoint::MidpointModel, mhd_cert::quasi_static::midpoint::MidpointError>`
    (with `ReplayLimits`, `MidpointModel`, and `MidpointError` defined in
    `mhd-cert` and re-exported under `mhd::quasi_static::midpoint` so
    `mhd`-only callers retain stable non-deprecated paths after `0.3.0` removes
    `mhd::signed_current_replay`).
  - **Removed in `0.2.0` (breaking cleanups with documented replacements):**
    - Move single-fixture harnesses (`signed_current_replay::restart_observation`
      and `signed_current_replay::native_ct::hall_exchange`) out of the public
      library API into non-public integration test harnesses (no public library
      replacement; exercised via `cargo test`).
    - Remove `mhd::signed_current_replay::exterior::Rational::from_f64` in
      `0.2.0` (not retained on the deprecated `exterior` wrapper, so Tier 1
      `mhd-cert` and its re-exported `Rational` stay `f64`-free); replace it
      with the Tier 2 boundary helper `mhd::binary64::rational_from_f64` for
      callers converting binary64 inputs before calling `mhd-cert`.
- Organize `mhd-cert` by physics domain (`quasi_static`, `wall_circuit`,
  `ct_induction`, `hall_helicity`), and unify duplicated `Shape`/`Grid` and
  exact rational/interval types.
- Reconcile the Lake subprojects and prepare `crates/mhd-kernels` for direct
  whole-crate Charon extraction under the unified `capture.toml` CLI instead of
  adding more standalone Lake replay scripts.

### Phase 2: Adopt Shared `hce` Protocol & Upgrade `PeriodicMhd3`
- Wire the published `hce` crate (`../issy/hce`, `MIT OR Apache-2.0`) and adopt
  `Owner`/`Prepared`, `Verdict`/`Checked`, `CancellationToken`/`FlagCancellation`,
  `CanonicalId`, and `ExactSum64` across `mhd`'s thin adapter boundary. Adopt
  `hce::WorkBudget`/`WorkMeter` on the new `hce::SimulationModel` entry points
  with explicit per-dimension charging rules: action accounting is enforced by
  the supported outer entry points (`SimulationModel::prepare_owned` via
  `Owner::prepare`, which reserves the single `actions` charge for the attempt),
  while `prepare_step` precharges only logical 64-bit words read across each
  grid-field pass (counting repeated passes separately) into `read_words` and
  solver iterations into `rounds` (never double-charging `actions`). For
  `PeriodicMhd3`'s nested sibling-crate solves (`max::Circuit::solve_potential`
  and `navier`'s fluid `prepare` and `measure_for_energy` calls), Phase 2
  either coordinates metered sibling entry points accepting
  `&mut hce::WorkCharge` with per-pass and per-iteration hooks or computes via
  checked arithmetic and precharges upfront a conservative upper bound covering
  every covered field read and round in each nested solve (including pre-loop
  input validation, initial measurement, all configured solver iterations and
  their per-iteration passes, and any post-loop accounting passes), refusing
  before invoking the nested solver if the full bound overflows or cannot be
  reserved (and retaining that reservation on both success and failure so
  `WorkBudget` ceilings are never breached). Independently of how work is
  charged, the Phase 2 `hce` path for `PeriodicMhd3` requires cancellation
  propagation into every nested solve (via a cancellation-aware `max` electric
  solve entry point and forwarding `hce::CancellationToken` into `navier`'s
  fluid cancellation hook so both poll between iterations) and propagates
  observed cancellation out of `prepare_step` as `BuildError::Cancelled` while
  retaining all billed work. Custom `Owner::prepare` callbacks that invoke
  `SimulationModel::prepare_step` directly multiple times with the same
  `&mut WorkCharge` must reserve one additional `actions` unit per extra
  invocation beyond the owner's initial reservation, and any direct
  `WorkMeter`-taking entry point outside `Owner::prepare` either routes through
  `Owner::prepare` or calls a shared internal stepping helper parameterized
  over a private charge-only trait (`charge_reads` / `charge_rounds`,
  implemented for both `hce::WorkCharge` and `hce::WorkMeter`) while reserving
  its own `actions` charge at its outer boundary. This forms a distinct
  multi-dimensional budget contract, while existing single-scalar `StepBudget`
  and `HallCtBudget`
  admission behavior stays unchanged on legacy entry points until those entry
  points are retired in a breaking release.
- Implement `hce::SimulationModel` and `hce::CertifiedObserver` in Phase 2 for
  both `HallCt3` and `PeriodicMhd3` (`quasi_static`). Because
  `SimulationModel::prepare_step` returns an owned successor `State` while `&State`
  is borrowed and `Prepared::commit` returns the retired `State` in
  `CommitReceipt`, retain `HallCt3`'s local workspace-taking
  `prepare`/`advance` entry points, and introduce a separate `'static` owned
  state and receipt pair (`QuasiStaticState` / `QuasiStaticReceipt` over
  `Arc<Model>`, with `QuasiStaticReceipt::midpoint_replay` mirroring
  `StepReceipt::midpoint_replay`'s `(current_exponent: i16, limits: ReplayLimits)`
  signature) for `PeriodicMhd3`'s `hce` adapter so the borrowed `MhdState<'a>`
  and `StepReceipt<'a>` types (including `advance(timestep, limits, budget)`,
  `electric() -> &PotentialSolution<'a>`, and
  `mhd::StepReceipt::midpoint_replay`) remain intact through both `0.2.0` and
  `0.3.0`. Retiring the legacy borrowed `MhdState<'a>`/`StepReceipt<'a>` types
  and `HallCt3`'s local workspace-taking entry points is gated on verifying
  steady-state allocation-free stepping without placing shared mutable handles
  inside `State` (either via an explicit caller-driven recycle method accepting
  retired `CommitReceipt` states back into an adapter-owned pool disjoint from
  `State`, or via an upstream `issy/hce` workspace and state-buffer lifecycle
  hook; callers that retain receipts or `snapshot` clones intentionally keep
  one buffer per retained copy) without unacceptable lock contention, and is
  scheduled only for a subsequent breaking release (`0.4.0` or later) once that
  criterion is met (leaving `QuasiStaticReceipt::midpoint_replay` as the
  retained public binder thereafter).
- Evolve `PeriodicMhd3` (`quasi_static`) to `'static` `Arc<Model>` ownership,
  reusable scratch workspace, conservative float fast-path energy filtering with
  exact `BigInt` fallback (preserving the exact post-accumulation timestep
  scaling and outward threshold acceptance semantics of `src/energy.rs` by
  default), spatially varying `B`, external forcing, and Schur-complement
  strong-coupling solves.
- Add fluid coupling to `HallCt3`: start with fixed-guide tangent coupling
  (matching the motional and Lorentz tangent verified in `NativeCtReplay.lean`),
  then extend to full nonlinear evolving-field motional/Lorentz coupling with
  dedicated discrete conservation and verification work for the evolving-field
  operators.

### Phase 3: `marcellus` / `marceline` CAD, Agentic Harness, and RL Integration
- Add shared read-only `FieldView` descriptors on top of the Phase 2
  `hce::SimulationModel` and `hce::CertifiedObserver` implementations for
  `HallCt3` and `PeriodicMhd3` (`quasi_static`), and implement
  `hce::SimulationModel` / `hce::CertifiedObserver` for any new regimes
  introduced in Phase 3 (such as `ResistiveCt3` or coupled fluid-Hall models).
- Register `mhd` models as `marceline` plugins in Bevy with non-blocking
  background stepping, live `FlagCancellation` abort, interactive `Control`
  actuation, and deterministic `snapshot`/`restore` rollouts for RL and agentic
  parameter sweeps.

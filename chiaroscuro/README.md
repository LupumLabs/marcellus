# chiaroscuro

`chiaroscuro` is a Rust workspace for long-horizon fundamental analysis,
machine-checked accounting verification, and constrained generative modeling of
intrinsic value. It models accounting statements, capital structures, reporting
context, and cross-sectional firm history rather than market prices or intraday
microstructure.

## Workspace architecture

| Crate / Path | Role |
| --- | --- |
| `crates/scuro-kernel` | `#![no_std]`, zero-dependency, `forbid(unsafe_code)` exact integer and rational accounting kernels extracted directly to Lean 4 via Charon and Aeneas (54 modules: `wide` plus 53 *Security Analysis* kernels). |
| `crates/scuro` | Tensor-free, deterministic domain core: XBRL/DTS ingestion, bitemporal point-in-time cutoffs, multi-currency FX translation, survivorship registry, three-statement articulation, Geoff Gannon and Verdad-inspired structural models, and 53 *Security Analysis* accounting audits wired to `scuro-kernel` with exact `BigInt` fallbacks. |
| `crates/clero` | Burn `0.21.0` six-head causal encoder (Structure, Flow, Near-Horizon, Cycle, Cross-Section, Regime) with peer attention, head ablation, and cutoff-pure feature extraction. |
| `crates/claro` | Burn `0.21.0` accounting-constrained probabilistic decoder, `CorporateDynamicsModel`, paired Common-Random-Numbers (CRN) `FundamentalStressSuite`, valuation lenses, and walk-forward sequence trainer. |
| `proofs/security-analysis` | Reproducible Charon + Aeneas + Lean 4 (`v4.31.0`) proof package verifying 427 audited theorems over extracted production `scuro-kernel` code across 54 proof submodules plus root `SecurityAnalysis.lean`. |

## v0.14.0 highlights

- **Machine-checked *Security Analysis* accounting laws:** 94 `--start-from`
  extraction entrypoints (412 concrete local LLBC functions, 113 pinned
  production input files) extracted directly from `scuro-kernel` and proved in
  Lean 4 with zero `sorry`, zero local stdlib bridges, and axiom closure
  audited strictly within `{propext, Classical.choice, Quot.sound}`. Covers
  senior waterfalls, asset floors, dilution, corporate pyramiding, clean
  surplus, reserve smoothing, depreciation normalization, lease coverage,
  wasting-asset depletion and sinking funds, debt maturity walls, collateral
  and additional-bonds covenants, contractual earnings ceilings (Interborough
  1917/1928), Form I/II maintenance adequacy and gaming invariance, and
  redundant-cash distribution asymmetry (White Motor, Westmoreland Coal,
  Northern Pipe Line).
- **Strictly price-free fundamental core (`scuro`):** Bitemporal knowledge-time
  cutoffs prevent lookahead across restatements and reporting lags;
  `FxNormalizationProfile` performs cutoff-pure multi-currency translation;
  unit expressions prevent implicit currency or share-count mixing; Gannon and
  Verdad-inspired models cover bank/insurer normalization, franchise retention,
  cost of growth, cash conversion, net-net survival, and deleveraging.
- **Six-head causal encoder (`clero`):** Generic over Burn's `Backend` trait
  with configurable residual fusion, peer attention, head ablation, corporate
  structure and float features, and cutoff-pure Gannon quality diagnostics.
- **Constrained corporate dynamics and CRN stress testing (`claro`):**
  Generates exact double-entry trajectories by construction (zero plug),
  modeling operating leverage, sticky fixed costs, dynamic working capital, NOL
  tax shields, multi-tranche debt rollover schedules, deferred-revenue float,
  cumulative preferred dividend stoppers, and macro credit regimes. Paired CRN
  stress suites isolate structural treatment effects from Monte Carlo noise.

## Formal verification trust boundary

Lean 4 proofs in [proofs/security-analysis](proofs/security-analysis/README.md)
verify the extracted `scuro-kernel` functions directly under pinned Rust,
Charon (`0.1.232`), Aeneas (`daa85d7e`), and upstream Aeneas Lean models, with
zero local stdlib bridges. They do not verify the Rust compiler itself or the
outer `Decimal` / `BigInt` adapters in `scuro`; parity between the `scuro-kernel`
fast path and `BigInt` fallback is property-tested in `scuro` (alongside
accounting, serialization, and temporal causality invariants across `scuro`,
`clero`, and `claro`).

## Quickstart: runnable showcase

Run the deterministic, zero-network release showcase to see three Lean-verified
*Security Analysis* audits (Interborough 1917/1928, Form I maintenance-gaming
invariance, White Motor / Northern Pipe Line) followed by a 5-year paired CRN
stress suite in `claro`:

```sh
cargo run -p claro --example release_showcase --locked
```

## Verification

Requires Rust `1.92+` (edition 2024). Workspace crates forbid `unsafe` code.

```sh
cargo test --workspace --locked
cargo clippy --workspace --all-targets --locked -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps --locked
cargo package --workspace --offline --locked
```

Verify the Lean 4 proof package integrity manifests, source hashes, generated
Lean hashes, forbidden-hole scans, and `AxiomAudit.lean` coverage using Python
3.11+ (stdlib only):

```sh
PYTHONDONTWRITEBYTECODE=1 python3 proofs/security-analysis/check.py
PYTHONDONTWRITEBYTECODE=1 python3 proofs/security-analysis/test_check.py
```

For full fresh Charon + Aeneas extraction and clean-room Lean 4 proof replay
(including Apple Silicon macOS pinned binary requirements and cross-platform
Lean verification options), see
[proofs/security-analysis/README.md](proofs/security-analysis/README.md).
To validate AsciiDoc documentation and cross-references (requires Ruby bundler
gems installed via `bundle install`):

```sh
make check
```

## Documentation

- [DOCS.adoc](DOCS.adoc): architecture, pipeline, and service boundaries.
- [CHANGELOG.md](CHANGELOG.md): `v0.14.0` release notes.
- [proofs/security-analysis/README.md](proofs/security-analysis/README.md):
  Lean 4 proof package layout, pinned toolchain, and replay instructions.
- [docs/lit-review/security-analysis-domain-model.adoc](docs/lit-review/security-analysis-domain-model.adoc):
  chapter-by-chapter formalization of Graham & Dodd's *Security Analysis*.
- [docs/prd/index.adoc](docs/prd/index.adoc): product requirements and fact
  model specifications.
- [docs/supply-chain.md](docs/supply-chain.md): dependency and supply-chain
  audit notes.
- [todos.adoc](todos.adoc): dependency-ordered backlog and progress log.

## License

AGPL-3.0-only.

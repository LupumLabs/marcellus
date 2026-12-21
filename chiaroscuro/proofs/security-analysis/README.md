# Security Analysis Lean 4 Proof Package

This directory contains the reproducible Charon + Aeneas + Lean 4 verification
package for `crates/scuro-kernel`. Production Rust accounting kernels in
`scuro-kernel` are translated directly into Lean 4 and proved against
mathematical specifications and Graham & Dodd *Security Analysis* invariants.

## Verified scope

- **Extracted Rust crate:** `crates/scuro-kernel` (`#![no_std]`, zero runtime
  dependencies, `forbid(unsafe_code)`): 54 kernel modules (`wide` plus 53
  *Security Analysis* domain modules).
- **Wired `scuro` models:** 54 tracked wiring files in `crates/scuro/src/accounting/`
  (`kernel_bridge.rs` plus 53 model modules), pinned in `production-inputs.json`
  alongside workspace manifests and `scuro-kernel` sources (113 files total).
- **Extraction footprint:** 94 `--start-from` entrypoints, 412 required local
  LLBC functions, 589 generated Lean definitions (`SecurityAnalysis/Generated/Funs.lean`),
  and 255 generated Lean types (`SecurityAnalysis/Generated/Types.lean`).
- **Lean 4 proof modules:** 54 submodules under `SecurityAnalysis/` plus root
  `SecurityAnalysis.lean`, containing **427 audited theorems** tracked in
  `AxiomAudit.lean` (plus auxiliary helper lemmas).

## Pinned toolchain and platform constraints (`toolchain.json`)

| Component | Pinned Version / Revision | Host Target |
| --- | --- | --- |
| Rust (Charon extraction) | `nightly-2026-06-01` (`14210df0e`) | `aarch64-apple-darwin` |
| Charon | `0.1.232` (`340b1af4df92608d0911fc2ba26eef3fd3a30ab4`) | `aarch64-apple-darwin` |
| Aeneas | `daa85d7e89400fa978be83fedbc7e475a83f0889` | `aarch64-apple-darwin` |
| Lean 4 | `leanprover/lean4:v4.31.0` | `arm64-apple-darwin24.6.0` |
| Mathlib | `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f` | Lake package pin |

**Important replay prerequisite:** `check.py --regenerate` and
`check.py --lean-check` enforce exact SHA-256 and byte-size identities against
`toolchain.json` for `charon`, `charon-driver`, `aeneas`, `rustc`, `cargo`,
`lean`, `lake`, and five Lean/Lake macOS shared libraries (`lib/lean/*.dylib`).
Because `toolchain.json` pins Apple Silicon macOS (`aarch64-apple-darwin`)
artifacts:

- **Mode 1 (read-only integrity check)** is fully portable across macOS, Linux,
  and other platforms using Python 3.11+ standard library alone.
- **Mode 2 (strict pinned replay via `check.py --regenerate --lean-check`)**
  requires Apple Silicon macOS with matching pinned toolchain binaries,
  pre-populated upstream Lake package checkouts under `.lake/packages` matching
  `lake-manifest.json`, and no unbound `.cargo/config` or `.cargo/config.toml`
  in ancestor directories or `CARGO_HOME`. Running strict replay on Linux,
  x86_64, or with locally rebuilt Charon/Aeneas binaries whose SHA-256 digests
  differ from `toolchain.json` will fail the binary-identity gate before
  extraction or Lean compilation begins.
- **Independent verification on other hosts:** On Linux or non-matching hosts,
  proof verification and extraction-parity checking remain two separate steps:
  1. *Proof and axiom verification:* with Lean `v4.31.0` (`elan` / `lake`), run
     `lake build` and `lake env lean AxiomAudit.lean` inside
     `proofs/security-analysis/` and inspect the output to confirm that all 427
     audited theorems print axiom closures strictly within
     `{propext, Classical.choice, Quot.sound}` with zero `sorry` warnings.
  2. *Extraction-parity check (optional, separate):* rebuild Charon and Aeneas
     from the pinned revisions above, regenerate `Types.lean` and `Funs.lean`,
     and compare their SHA-256 hashes against `artifacts.json`. Matching hashes
     confirm Rust-to-Lean extraction parity only and do not substitute for
     compiling the proofs or auditing `AxiomAudit.lean`.

## Trust boundary

- Proved: every audited theorem in `AxiomAudit.lean` holds over the
  Aeneas-translated Lean representation of production `scuro-kernel` functions,
  with zero `sorry`, zero `axiom`/`opaque`/`admit`/`native_decide`/`unsafe`
  declarations across generated and hand-written proof files, zero local stdlib
  bridges, and axiom closure strictly within
  `{propext, Classical.choice, Quot.sound}`.
- Assumed / outside this proof boundary: pinned Rust/Charon/Aeneas translation
  soundness, upstream Aeneas Lean models, the Rust compiler itself, and the
  `Decimal` / `BigInt` outer adapters in `scuro` (which are property-tested
  against the `scuro-kernel` fast path in `cargo test -p scuro`).

## Verification commands

### 1. Portable read-only integrity check (Python 3.11+ stdlib only)

Runs on any platform without Rust nightly, Charon, Aeneas, or Lean installed.
Validates manifest schemas, Lake/Lean/Aeneas pins, all 113 production input
SHA-256 digests, generated Lean artifact hashes and symbol inventories,
forbidden-declaration scans, and `AxiomAudit.lean` completeness:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 proofs/security-analysis/check.py
PYTHONDONTWRITEBYTECODE=1 python3 proofs/security-analysis/test_check.py
```

### 2. Strict pinned fresh extraction and clean-room Lean 4 replay (Apple Silicon macOS)

Requires Apple Silicon macOS binaries and `lib/lean/*.dylib` libraries matching
the SHA-256 digests recorded in `toolchain.json`, plus pre-populated pinned
upstream packages in `proofs/security-analysis/.lake/packages`.

Re-extracts LLBC from a clean git-archive snapshot overlaid with the pinned
production inputs, regenerates Lean via Aeneas, checks byte-for-byte parity
against `SecurityAnalysis/Generated/{Types,Funs}.lean`, copies proof sources to
a clean directory with project artifact caching disabled, runs `lake --no-cache build`,
and verifies `AxiomAudit.lean` against `{propext, Classical.choice, Quot.sound}`.

Pass `--timeout-seconds 1800` when running a cold full build of all 55 Lean
modules:

```sh
PYTHONDONTWRITEBYTECODE=1 python3 proofs/security-analysis/check.py \
  --regenerate \
  --lean-check \
  --aeneas-root /path/to/aeneas \
  --rust-bin /path/to/rust/nightly-2026-06-01/bin \
  --lean-bin /path/to/lean-v4.31.0/bin \
  --evidence-dir /tmp/security-analysis-evidence \
  --timeout-seconds 1800
```

Evidence directories are create-only; `check.py` never mutates repository
manifests, generated Lean files, or hand-written proofs.

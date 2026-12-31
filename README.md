# Marcellus

Verified physics, numerical simulation, fundamental finance, and audio
environments from [Lupum](https://lupum.io), built for both standalone
scientific computing and verifiable-reward learning (RLVR) alongside
[`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) (*Methods for Learning
Provably*).

![Marcellus D07 First Light: Driven Hall Torus](https://lupum.io/pub/fusion-hero-ignition.gif)

*`max 0.2.0` + `navier 0.5.0` + `mhd 0.3.0` + `fusion 0.1.0` Beer-Lambert volume rendering on an `8 x 96 x 24` torus: driven excitation, `29.43 uJ` high-mode burst, and unforced resistive decay backed by 376 Lean 4 + Charon/Aeneas theorems in the D07 Hall torus showcase (within over 131,000 Lean theorems and lemmas across the `max`, `navier`, and `mhd` solver suites).*

## Engineering Commitments

- **No `unsafe` Rust:** Memory safety and checked integer or binary64
  accounting are enforced statically across every crate.
- **Explicit budgets and refusal contracts:** Operations meter work, refuse
  non-finite or out-of-domain inputs before mutating state, and return
  auditable receipts instead of silently clamping.
- **Lean 4 + Charon/Aeneas + RLVR workflow:** Critical numerical and accounting
  kernels are written in restricted `#![forbid(unsafe_code)]` Rust with checked
  arithmetic, extracted via pinned Charon/Aeneas into Lean 4 theorem suites
  (verified declaratively with [`MerCI`](https://github.com/LupumLabs/merci)),
  and exposed as deterministic verifiers whose receipts and shaped rewards feed
  RLVR training and route promotion in `LupumLabs/lupum` (`lupo`, `loup`,
  `maximus`).

## Crates in This Repository

| Path | Crates | Target Line | Description |
| :--- | :--- | :--- | :--- |
| [`max/`](max/) | `max`, `max-arith` | `0.2.0` | Zero-dependency conservative electromagnetic currents, steady heat certificates, and exact mesh transfers. |
| [`navier/`](navier/) | `navier`, `stokes`, `navier-env`, `navier-*` | `0.5.0` | 2D and 3D incompressible flow, conservative transport, event-driven simulation, and six verifiable RLVR environments (`navier-env`, Python `navier.rlvr` with TRL/verl adapters, and TypeScript bindings). |
| [`mhd/`](mhd/) | `mhd` | `0.3.0` | Periodic quasi-static MHD (Stokes plus steady currents), implicit Hall induction, formal certificates, and a five-family verifiable RLVR environment (`mhd::rlvr`, `mhd_rlvr` CLI/JSONL server). |
| [`chiaroscuro/`](chiaroscuro/) | `scuro-kernel`, `scuro`, `clero`, `claro` | `0.14.0` | Long-horizon fundamental analysis, 53 Lean-4-verified *Security Analysis* accounting kernels (427 audited public theorems across 1,605 Lean theorems and lemmas), Burn `0.21.0` six-head causal encoder (`clero`) and accounting-constrained decoder (`claro`), and paired CRN corporate-dynamics RLVR stress environments. |
| [`fusion/`](fusion/) | `fusion` | `0.1.0` | Standalone `#![no_std]` + `alloc` bounded simplicial geometry, Whitney cochains, and Beer-Lambert WGSL volume visualization of staggered scientific fields (built on `affectio`, `affectus`, and `hce`). |
| [`helena/`](helena/) | `helena` | `0.2.0` | Data-to-waveform synthesis, Haar-4/MR-STFT spectral verification, operational acoustic alerting, and Burn-backed conditional audio generation. |

### Permissive Foundations

Permissive (`MIT OR Apache-2.0`) mathematical and runtime primitives stay
strictly outside AGPL Marcellus in
[**`LupumLabs/lupum`**](https://github.com/LupumLabs/lupum), including
`cubical 0.2.0` (marked boxes, legal cubes, and count recursion), `lupum` (the
`#![no_std]` `Component` SDK that crates across `marcellus`, `wolfgang`, or
`merci` adopt via optional `--features lupum`), `lupum-plugin`, `maximum`,
`maximus`, `wolves`, `beowulf`, `minerva`, `loup`, `lupe`, and `lupo`.

### The Four `LupumLabs` Public Monorepos

| Repository | License | Scope |
| :--- | :--- | :--- |
| [**`LupumLabs/marcellus`**](https://github.com/LupumLabs/marcellus) (this repo) | `AGPL-3.0-only` | Scientific solvers, RLVR environments, ML, and simulation rendering (`max`, `navier`, `stokes`, `mhd`, `fusion`, `helena`, `chiaroscuro`). |
| [**`LupumLabs/lupum`**](https://github.com/LupumLabs/lupum) | `MIT OR Apache-2.0` | Permissive core: 5-crate SDK/gateway (`lupum`, `lupum-plugin`, `maximum`, `maximus`, `lupi`), CRDT/messaging (`rhapsody`, `rhapsode`, `fora`), and foundational kernels (`wolves`, `beowulf`, `minerva`, `cubical`, `dogfood`, `lupo`, `hce`, `anna`, `plethos`, `titania`, `wolfgang-mcp*`). |
| [**`LupumLabs/wolfgang`**](https://github.com/LupumLabs/wolfgang) | `AGPL-3.0-only` | Aristotelian ethics/policy runtime and document/media conversion (`ethos`, `kalos`, `kalos-display`, alongside permissive `ethica`). |
| [**`LupumLabs/merci`**](https://github.com/LupumLabs/merci) | `AGPL-3.0-only` | Proof-oriented CI, RFC 9162 receipt ledgers, and Lean graph tools (`merci`, `mercies`, `merciful`, `merciless`, `merci-ui`). |

## Building & Testing

Install the published crates directly from crates.io:

```sh
cargo add max@0.2 navier@0.5 mhd@0.3 fusion@0.1.0 helena@0.2
```

Or run the workspace test suites locally:

```sh
cargo test -p max --all-features
cargo test -p navier --lib
cargo test -p navier-env
cargo test -p mhd --features rlvr --lib --test rlvr_cli --test rlvr_corpus --example rlvr_rollout
cargo test -p mhd --doc
(cd fusion && cargo test --locked)
(cd chiaroscuro && cargo test --workspace --locked && cargo run --release -p claro --example release_showcase --locked)
```

Run the five-family verifiable MHD RLVR showcase or parallel split-safe
baseline benchmark:

```sh
cargo run --release -p mhd --features rlvr --example rlvr_rollout
cargo run --release -p mhd --features rlvr --bin mhd_rlvr -- benchmark --split test --difficulty easy --episodes 2 --threads 4
cargo run --release -p mhd --features rlvr --bin mhd_rlvr -- verify-batch --jsonl --threads 4 -
```

Proof verification entrypoints vary by component: `max`, `navier`, and `mhd`
define declarative suites in `proofs/verify.toml` (run with
`merci verify run hygiene` or `merci verify run default`; see
`navier/proofs/Verification.md` for Navier's pinned Minerva sibling prerequisite),
`helena` provides standalone Lean 4.31 modules and
`helena/proofs/verify_frame_advance.py` (see `helena/proofs/README.adoc`),
`chiaroscuro` provides the portable stdlib Python audit
`chiaroscuro/proofs/security-analysis/check.py` (see
`chiaroscuro/proofs/security-analysis/README.md`), and `fusion` is verified by
its Rust test suite without a separate `proofs/` tree. Downstream consumers
outside this workspace that want checked integer arithmetic in release builds
matching the Lean captures should set `[profile.release] overflow-checks = true`.
See each crate's `README.md` for API guides, Lean 4 proof targets, and
Python/TypeScript builds.

## License & Commercial Licensing

All code in this repository is licensed under the **GNU Affero General Public
License v3.0 only (`AGPL-3.0-only`)**. See [LICENSE](LICENSE) for full terms.

Commercial dual-licensing is available for teams using Marcellus or any of its
crates in proprietary software without AGPL-3.0 obligations. Contact
**licensing@lupum.io**.

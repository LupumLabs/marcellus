# Marcellus

Verified physics, simulation, and CAD environments from
[Lupum](https://lupum.io)—engineered for both standalone numerical simulation
and verifiable-reward learning (RLVR) alongside
[`LupumLabs/lupum`](https://github.com/LupumLabs/lupum) (*Methods for Learning
Provably*).

Every solver and certificate kernel in Marcellus is built around three
commitments:

- **No `unsafe` Rust:** Memory safety and deterministic integer/binary64
  accounting are enforced statically across every workspace crate.
- **Explicit budgets and refusal contracts:** Operations meter work, refuse
  non-finite or out-of-domain inputs before mutating state, and return
  auditable receipts rather than silently clamping.
- **Machine-checked foundations:** Critical numerical kernels pair executable
  Rust with Lean 4 proofs and pinned Charon/Aeneas extraction, verified
  declaratively with [`MerCI`](https://github.com/LupumLabs/merci).

## Crates

| Path | Crate | Description |
| --- | --- | --- |
| [`max/`](max/) | `max`, `max-arith` | Zero-dependency conservative electromagnetic currents, steady heat certificates, and exact mesh transfers |
| [`navier/`](navier/) | `navier`, `stokes`, `navier-*` | Conservative transport, incompressible Stokes flow, and event-driven physical simulation (with Python & TypeScript bindings) |
| [`mhd/`](mhd/) | `mhd` | Periodic quasi-static magnetohydrodynamics coupling staggered Stokes flow, steady currents, and implicit Hall induction |

Companion repositories:
- [**`LupumLabs/lupum`**](https://github.com/LupumLabs/lupum) — Permissive
  (`MIT OR Apache-2.0`) foundational libraries, runtime, and provenance core.
- [**`LupumLabs/merci`**](https://github.com/LupumLabs/merci) — Standalone
  proof-oriented CI, workspace hygiene, and evidence tooling (`MerCI`).

## Building & Testing

```sh
cargo test -p max --all-features
cargo test -p navier --lib
cargo test -p mhd --lib
```

Each component defines declarative verification suites in its
`proofs/verify.toml` (run with `merci verify run hygiene` /
`merci verify run default`). See each crate's `README.md` for API guides,
examples, Lean 4 proof targets, and Python/TypeScript binding builds.

## License & Commercial Licensing

All code in this repository is licensed under the **GNU Affero General Public
License v3.0 only (`AGPL-3.0-only`)**. See [LICENSE](LICENSE) for full terms.

Commercial dual-licensing is available for teams using Marcellus or any of its
crates in proprietary software without AGPL-3.0 obligations—contact
**licensing@lupum.io**.

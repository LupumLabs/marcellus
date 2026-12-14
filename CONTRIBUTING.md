# Contributing to Marcellus

Thank you for your interest in contributing to Marcellus.

## Contributor License Agreement (CLA)

Marcellus is open-source under the **GNU Affero General Public License v3.0
only (`AGPL-3.0-only`)** and is also offered by Lupum under commercial
dual-licensing terms.

Because commercial dual-licensing requires clear rights over the entire
codebase, **every external contribution requires a signed Contributor License
Agreement (CLA) before it can be merged**. By submitting a pull request, you
confirm that you have the right to contribute the work and are willing to grant
Lupum a perpetual, worldwide, non-exclusive, royalty-free license to distribute
and sublicense your contribution under both `AGPL-3.0-only` and commercial
terms. Please contact **licensing@lupum.io** if you have questions before
opening a large PR.

## Before Opening a Pull Request

All crates in this repository forbid `unsafe` code, require documentation on
public items, and disallow build/verification shell or Python scripts outside
binding packages (`*/py/`). Please run the standard checks from the repository
root:

```sh
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps
cargo test --workspace --lib
```

If you modify a kernel covered by Lean 4 proofs (`proofs/capture.toml` or
`proofs/verify.toml`), please run `merci verify run hygiene` and note the
affected proof targets in your PR description so they can be re-verified with
[`MerCI`](https://github.com/LupumLabs/merci).

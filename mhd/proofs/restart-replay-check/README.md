# Restart observation replay check

Run `merci verify run restart-replay --repo-root .` from the repository root. It
needs Elan, Git, curl and the `nightly-2026-06-01` toolchain installed through
`rustup`. Set `MERCI_AENEAS_ROOT` to the Charon and Aeneas bundle pinned in
[`capture.toml`](../capture.toml). Homebrew's zstd and GMP libraries must match the
pins there too. The check
regenerates the scalar kernel and compares it with the checked-in Lean
artifact before building the proof package.

The replay models the three-coordinate restart with independent analog
meter errors. The signed witness checks each meter in the same fixture and
decodes its heat in the query's units. The physical and PSD bounds have
separate meanings. The adjacent-increment check reuses the middle endpoint
error in the two reported increments with opposite signs. The Lean proofs
cover these five scalar executions and use the admitted fixture and signed
words as premises for the Rust API correspondence.

# Restart observation replay check

Run `sh proofs/restart-replay-check/check.sh` from the repository root with
Charon 0.1.232, its pinned Rust nightly, and Aeneas daa85d7e. The check
regenerates the scalar kernel and compares it with the checked-in Lean
artifact before building the proof package.

The replay models the three-coordinate restart with independent analog
meter errors. The signed witness checks each meter in the same fixture and
decodes its heat in the query's units. The physical and PSD bounds have
separate meanings. The adjacent-increment check reuses the middle endpoint
error in the two reported increments with opposite signs. The Lean proofs
cover these five scalar executions and use the admitted fixture and signed
words as premises for the Rust API correspondence.

# navier-action

Exact rational lower-bound (`DualArc`) and upper-bound (`PrimalPath`) action
certificate checkers and untrusted push-button producers for Navier's
perspective-metric action ledger.

- **Trusted boundary** (`model`, `poly`, `checker`): validates rational
  perspective-sum models, enforces canonical identity binding via
  `navier-core`, replays every univariate polynomial nonnegativity obligation
  through the Charon/Aeneas-captured `navier-arith::unit_sign` kernel, and
  returns exact rational `CertifiedLowerBound`, `CertifiedUpperBound`, and
  `CertifiedBracket` verdicts with exact `WorkUsage` accounting.
- **Untrusted producers** (`producer`, `benchmarks`): `synthesize_dual_certificate`,
  `synthesize_primal_witness`, and the Chebyshev fitting helpers construct
  unverified polynomial candidates that callers must pass to `verify_dual_arc`
  or `verify_primal_path`; the `certify_raw_dual`, `certify_raw_primal`, and
  `benchmarks::run_*` wrappers perform that replay verification before
  returning certified bounds.

Run the end-to-end calibration benchmarks:

```sh
cargo run -p navier-action --example action_bracket
```

## Migration from 0.1.0 to 0.2.0

- `SignEvidence` changed from a struct to an enum with variants
  `SignEvidence::Subdivision { scale, left_order, right_order, root, factor, leaves }`
  and `SignEvidence::Weighted { scale, left_order, right_order, root, offset, terms }`.
  Replace struct literals `SignEvidence { ... }` with `SignEvidence::Subdivision { ... }`,
  and destructure with `if let SignEvidence::Subdivision { root, factor, leaves, .. } = ev`
  (or `match ev { SignEvidence::Subdivision { .. } => ..., SignEvidence::Weighted { .. } => ... }`)
  wherever code previously accessed struct fields directly.
- Sign-replay refusal fields on `DualArcRefusal` and `PrimalRefusal` changed from
  `UnitSignRefusal` to `SignRefusal` (`SignRefusal::Subdivision(UnitSignRefusal)` or
  `SignRefusal::Weighted(UnitWeightedRefusal)`). Wrap existing `UnitSignRefusal`
  match patterns in `SignRefusal::Subdivision(...)` and handle the
  `SignRefusal::Weighted(...)` arm for exhaustive matches.

Licensed under `AGPL-3.0-only`.

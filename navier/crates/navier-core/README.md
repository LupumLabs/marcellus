# navier-core

`no_std`, zero-dependency protocol primitives shared across Navier checkers and
owned simulation workflows:

- `budget`: exact checked `u64` work metering (`WorkBudget`, `WorkUsage`,
  `WorkMeter`, `BudgetExceeded`).
- `owner`: prepare / commit / cancel ownership protocol (`Owner`, `Prepared`)
  enforcing exclusive mutable authority, shared-reference (`&S`) preparation
  (non-mutating when `S` has no interior mutability), atomic installation, and
  work-preserving cancellation on drop.
- `verdict`: four-outcome verification vocabulary (`Certified`, `Refuted`,
  `Inconclusive`, `Refused`) that separates mathematical refutation from
  resource or input refusal.
- `frame`: deterministic domain-tagged canonical binary framing
  (`FixedFrameWriter`, `FrameWriter`, `FrameReader`, `CanonicalId`).

Licensed under `AGPL-3.0-only`.

# Changelog

## 0.2.0 (2026-12-20)

### Verifiable RLVR environment (`mhd::rlvr` and `mhd_rlvr`)

- Added the five-family deterministic RLVR environment (`RlvrEnv`, `VecEnv`, `TaskSpec`, `TaskKind`, `EvalSplit`, `Difficulty`):
  - `TaskKind::AdaptiveWhistler`: adaptive pure-Hall CT timestep and solver selection (`Picard`, `Anderson`, `Newton`, `NewtonBackground`) gated pre-commit by `PreparedHallStep::certify_temporal` and `PreparedHallStep::certify_frozen`.
  - `TaskKind::ResistiveControl`: closed-loop resistive Hall control via bounded sinusoidal `CoilDrive` modes, timestep, and solver selection, gated pre-commit by `PreparedHallStep::certify_resistive_coercivity` and an outward-rounded peak edge-current safety bound.
  - `TaskKind::BranchWitnessSynthesis`: continuation slab-partition parameters with optional terminal point attachment verified through Tier-1 `certify_midpoint_branch`.
  - `TaskKind::MaterialWaveDesign`: layered periodic Hall-coefficient profile and timestep inverse design verified by multi-step `WaveRun` field and defect bounds.
  - `TaskKind::StokesShearControl`: coupled 3D periodic Stokes-MHD shear damping via per-step 3-axis imposed induction, timestep, and Anderson depth, verified by exact `BigInt` `EnergyLedger` closure, per-cell thermal hotspot limits, and optional Tier-1 `MidpointModel` binding.
- Added canonical version-2 binary transcripts (`Transcript`, `MHDRLVR\x02`) with internal SHA-256 commitments (zero extra Cargo dependencies) and hermetic replay verification via `replay_and_verify` and `replay_and_verify_parallel`.
- Added split-safe seeded `BenchmarkSuite` evaluation (`BenchmarkSuite::evaluate_parallel`), digest-bound report regression comparisons (`compare_suite_reports`), `CurriculumScheduler` with hysteresis and transition generations, and `BaselinePolicy::{ZeroControl, HeuristicClosedLoop}` references.
- Added verifiable `RewardScheme` (`BinaryVerified`, `GatedEfficiency`, `ShapedWithStrictGap`), standardized GRPO and leave-one-out centered RLOO group advantage scoring (`score_group`, `score_group_with_budgets`), and bounded unbiased `pass_at_k`.
- Added dense numeric feature and action codecs (`Observation::to_feature_vector`, `decode_normalized_action`), bounded JSON action parsing, deterministic JSONL stdio session serving (`RlvrSession` and `mhd_rlvr` invoked with no arguments), standalone `mhd_rlvr` `verify`, `verify-batch`, and `benchmark` subcommands, and verifiable `RolloutRecord` JSONL dataset auditing (`audit_rollout_dataset_parallel`).
- Added end-to-end five-family showcase (`examples/rlvr_rollout.rs`), CLI integration tests (`tests/rlvr_cli.rs`), and adversarial boundary corpus tests (`tests/rlvr_corpus.rs`).

### Solver & certification foundations

- Added `HallCtState` checkpoint/restore (`HallCtState::checkpoint`, `HallCtState::restore_checkpoint`), prepared resistive coercivity certification (`PreparedHallStep::certify_resistive_coercivity`), and deterministic Fourier spectral summaries (`HallCtState::spectral_summary`, `HallCtSpectrum`).
- Added per-step imposed magnetic induction control (`MhdState::advance_with_induction`, `OwnedMhdState::advance_with_induction`) and owned periodic Stokes-MHD state (`OwnedMhdState`).

## 0.1.0 (2026-12-08)

- Initial release of periodic quasi-static Stokes-Max MHD (`PeriodicMhd3`, `MhdState`, exact discrete energy ledgers and per-cell Ohmic heating), implicit constrained-transport Hall induction (`HallCtModel`, `HallCtState`), and formal certification modules (`certs`).

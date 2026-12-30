# Changelog

## 0.3.0 (2026-12-30)

This is a breaking Rust API release. The transcript format, dataset record
format and session protocol are unchanged from 0.2.0.

### Migrating from 0.2.0

- Import the checked operations from `outward_log`, `replay::thermal`,
  `replay::neutral`, `replay::accretive_repair` and `simplicial_helicity`.
  Their `kernel` modules are private. For example, `outward_log::log_ratio`
  returns `Result<LogRatioBracket, OutwardLogError>` at runtime. Match
  `Ok` and `Err` in place of the former constant function's
  `LogRatioOutcome` variants. Use `ThermalReplayWorkspace` for thermal
  checks and `verify_neutral_stage` for a neutral stage. Internal limb
  arithmetic and `column_matrix_gram_norm_upper_f44` have no standalone
  public replacements.
- Replace `MAX_COUPLING_DEPTH` with `CouplingWorkspace::max_depth()`.
  The inclusive maximum remains 32. Witness synthesis can return
  `SimplicialHelicityError::Rejected(SimplicialReject::CapacityExceeded)`.
  Handle this error in place of sizing against `MAX_SYNTHESIS_WITNESS_BYTES`.
  The allocation ceiling is unchanged.
- Use the parent Hall and shock certificate modules for checked entry
  points. Their `kernel` modules are private. For example,
  `certs::shock_stokes_spline::graph_wall::verify_nonlocal_subshock_cut`
  checks a cut. Call
  `certs::hall::h2_shadow::verify_ideal_hall_negative_energy_n8_boxed`
  with the three witness arrays. The checker allocates its own scratch
  space and `IdealNegativeEnergyScratch` is no longer public.
- Use the parent `certs::kyp_stein` certificate modules in place of their
  private `kernel` modules. For example, call
  `critical_endpoint::verify_critical_endpoint_riccati_and_hall` and
  match failures on `critical_endpoint::CriticalEndpointKypSteinError`.
  Match the error in each public verifier's return type. Some wrappers
  translate rejections. Others expose them directly, as in
  `hall_contrast::verify` and `hall_contrast::verify_split`, which still
  return `Result<(), hall_contrast::Rejection>`.
- Read `StepReceipt`, `OwnedStepReceipt` and `EnergyLedger` through methods.
  For example, replace `receipt.energy.ohmic_heat` with
  `receipt.energy().ohmic_heat()`. Use `into_cell_ohmic_heat()` on either
  periodic receipt to move the per-cell vector out without copying it.
- Read `hall_ct::HallCtReceipt` through same-name getters such as
  `receipt.energy_defect()`. The type remains `Copy`. A prepared step can
  still be cancelled after its measurements become available.
- Import native grid, circuit and solver types from `mhd::interop` in place
  of the crate root. Replace `StepLimits` literals with `StepLimits::new`
  for explicit settings or `StepLimits::for_grid` for a preset.
- Include a fallback arm when matching `Error`, `CouplingError`,
  `ArithmeticStage`, `EnergyCheck`, `HallCtError`, `HallCtStage`,
  `CertifyError` and the optional `ReplayStepError`.
- Default builds include simulation and its acceptance checks. Enable
  `cert` for the offline checkers, Hall branch and material certificates,
  midpoint replay, integer mesh witnesses and the NativeCt tangent binder.
  Enable `rlvr` for the environments and the `mhd_rlvr` binary. It enables
  `cert` as well.

### Added

- `case` builds periodic SI models and Hartmann, Hall wave and eddy-ring
  presets. `experiment::Run` steps to observation times with an explicit
  accepted-step budget. `PeriodicSample` records each step's energy and
  residuals.
- `hall_ct::coupled` advances velocity and face flux together about a
  fixed guide field. `CoupledTrajectory` bounds drift over a contiguous
  run. The `cert` feature adds exact NativeCt tangent replay.
- `eddy` advances closed, inductively coupled winding circuits. Its
  receipts expose exact currents, work and heat, with checked binary64
  projection and lossless signed-byte export.
- `simplicial_helicity` measures axial and full periodic helicity.
  `io` writes ParaView image data and time series. `io::checkpoint`
  saves and checks versioned restart frames for periodic, Hall and
  coupled states.
- `mhd_rlvr verify-batch --jsonl` names the first rejected line, the
  reason and the differing verdict fields. Library callers can use
  `DatasetAuditReport::audit` and `DatasetAuditError`.

### Changed results

- The four Hall families of the RLVR environment now replay bit for bit on every platform. In 0.2.0, the platform math library and RustFFT's CPU-specific kernels changed the low bits of states, observations, feature vectors, margins and error bounds, so `verify-batch --jsonl` could reject valid records written on another platform. The solvers and observations now use in-crate versions of `hypot`, sine, cosine, `atan2`, `ln_1p` and the Fourier transform.
- `StokesShearControl` uses the same functions, but still depends on the platform sine and RustFFT through Navier. The recorded test episodes match between x86-64 Linux and arm64 macOS. Other builds and platforms are not guaranteed to match.
- `MaterialWaveDesign` scales its accumulated-defect limit with the timestep, without rounding the ratio. With a fixed limit, a run at the shortest timestep could pass with Hall coefficients that were wrong by several percent.
- `StokesShearControl` requires every kinetic energy that the exact flow on the same grid could have to lie inside the target band. One coarse step could end in the band at 26% of the initial energy when the exact flow ends at 15%. The bound also covers solver residuals: under a loose tolerance, a step that moved nothing could pass. The hotspot limit now applies both to the reported heat of every cell, as before, and to an upper bound on the Ohmic heat that any one cell gets from the exact flow. One coarse step could report less than 0.4 J in a cell that gets 0.51 J. Long steps can therefore be refused more often. The Ohmic heat target must now be met by a lower bound on the heat of the exact flow, not by the reported value.
- When `StokesShearControl` refuses a solved step because a measured result is not finite, it reports the gates that the step had passed. It reported every gate as failed.
- `ResistiveControl` compares the exact fluctuation energy with the target band. It compared the rounded energy, so a field just outside the band could pass.
- `RlvrEnv::new` refuses a `MaterialWaveDesign` task whose cells are not unit cubes. It accepted such a task and then certified it on a unit grid.
- `RlvrEnv::new` refuses a task whose initial state has no finite observation. It accepted such a task. Its steps mostly returned an error, but a custom task whose first step led to a finite state could be used and is now refused.
- Because of these changes, an episode that 0.2.0 verified can now fail. The `heuristic_closed_loop` baseline still verifies every episode in the README table, but uses more credits.
- Dataset records written by 0.2.0 can fail an audit. `AdaptiveWhistler`, `ResistiveControl` and `BranchWitnessSynthesis` records can differ in the low bits of their margins and error bounds. A `ResistiveControl` record whose energy only rounded onto the edge of the band is no longer verified. `MaterialWaveDesign` and `StokesShearControl` records can differ in their margins, target errors, progress and verified flag. Replay the transcripts to write new records. The transcript format and digests are unchanged.
- The crate no longer builds for 32-bit x86 without SSE2 (`i586` targets). The x87 unit rounds every result twice, which can break outward error bounds as well as replay. `i686` targets are not affected.
- Replaced the `rustfft` dependency with `num-complex`. The Hall transforms accept the same grid sizes, with the same work credits.

### Fixed

- Exact Hall sums always round by the sign of the tail. When a sum lay halfway between two values and most of it had cancelled, the small remaining terms could be rounded away before they decided the direction. The same is fixed for results that round to a subnormal number. The reported error bound still covered the result.
- `verify_decoupled_high_kyp_margin` refuses margins that it accepted because a 129-bit product wrapped. This needed parameters near the `u64` limit and a build without overflow checks. Other builds panicked.
- The bounded and relative helicity checks and `synthesize_handle_witness` refuse a mesh with a face that belongs to no tetrahedron. Such a face could hide a handle, and the accepted relative helicity then depended on the gauge.
- `verify_2t_sonic_obstruction_all_lambda` returns `CollapsedSmallAForAllShocks` where it returned `SonicMarginOpen` although its exclusion test fails for every shock. This needed `a * alpha > 3/22`.
- `certify_midpoint_branch` tries a second, larger radius when rounding a tiny residual up to one unit makes the first one fail. It could refuse fields that hardly move when the contraction bound was above 15/16.
- `verify_cell_at` and `verify_global_at` exclude a cell whose coupled bounds leave no feasible diagonal. They returned `Inconclusive`, so a cover could stop verifying when an excluded leaf was cut.
- Corrected two field descriptions: `SonicObstructionParams` takes the full velocity jump `d`, and `hall_inverse_det_scaled` has the scale `hall_den^6`.
- `RlvrEnv::reset` keeps the cancel token that callers already hold, unless it was cancelled. Before, a reset disconnected it. A handle taken before a reset now also stops later episodes, so disarm a timeout that was meant for one episode.
- `mhd --help` reports a failed write, and `mhd` and `mhd_rlvr` keep their exit codes when standard error is closed. In 0.2.0, both cases panicked.
- A dataset audit reports the first bad record once every header is valid. Before, a replay error in a later record hid a forged verdict. A replay that panics now fails its own record with one thread too.

### Performance

- Hall steps take 17 to 53% less time on a 12^3 grid with the same results. The solver keeps the exact divisor of each repeated area, and Newton no longer computes a fixed-point update that it discarded.
- `OdeChainVerifier::push_slab` skips the leading zero bits in its divisions.
- Coupled Stokes steps take 38 to 54% less time on 4^3 and 8^3 grids, with the same results. A step reuses the Lorentz load of the accepted state, and transfers sum in 128 bits when the exponents allow it.

### Documentation

- Stated what the gates of each task family leave open, and the meaning and units of `worst_certified_error` for each family.
- Removed the claim that the RLVR environment is formally verified. Its gates are numerical certificates that trust the native stencils and outward rounding.
- Added trust boundaries for the resistive coercivity and wave comparison certificates, and corrected the description of which certificates reach `BranchVerifier` and `verify_midpoint`.
- Documented the `mhd_rlvr` exit codes and rewrote the README introduction to cover Hall induction, certificates and the RLVR environment.
- Removed commands for a verification suite and scripts that are no longer in the repository.
- Refreshed the `native-ct-replay`, `hall-binding` and `hall-primitive` captures, whose source positions were out of date. Their definitions are the same, and all 44 captures match the current Rust sources.
- Corrected the 0.1.0 and 0.2.0 entries below.
- Updated the lockfile to Navier 0.4.1 and cleared the Clippy 1.98.0 lints. A source build now needs only the Max and Navier checkouts. The Navier requirement is still 0.4.0 or later within 0.4.

## 0.2.0 (2026-12-21)

### Changed dependencies

- The public `navier` dependency moved from 0.3 to 0.4. Code that passes `navier` types to `mhd` must use `navier` 0.4.
- Added a dependency on `rustfft` 6.4.

### Verifiable RLVR environment (`mhd::rlvr` and `mhd_rlvr`)

- Added the five-family deterministic RLVR environment (`RlvrEnv`, `VecEnv`, `TaskSpec`, `TaskKind`, `EvalSplit`, `Difficulty`):
  - `TaskKind::AdaptiveWhistler`: adaptive pure-Hall CT timestep and solver selection (`Picard`, `Anderson`, `Newton`, `NewtonBackground`) gated pre-commit by `PreparedHallStep::certify_temporal` and `PreparedHallStep::certify_frozen`.
  - `TaskKind::ResistiveControl`: closed-loop resistive Hall control via bounded sinusoidal `CoilDrive` modes, timestep, and solver selection, gated pre-commit by `PreparedHallStep::certify_resistive_coercivity` and an outward-rounded peak edge-current safety bound.
  - `TaskKind::BranchWitnessSynthesis`: continuation slab-partition parameters with optional terminal point attachment verified through Tier-1 `certify_midpoint_branch`.
  - `TaskKind::MaterialWaveDesign`: layered periodic Hall-coefficient profile and timestep inverse design verified by a multi-step `WaveRun` accumulated-defect bound.
  - `TaskKind::StokesShearControl`: coupled 3D periodic Stokes-MHD shear damping via per-step 3-axis imposed induction, timestep, and Anderson depth, verified by a `BigInt` energy balance within the joule limit, a limit on each cell's heat in a single step, and optional Tier-1 `MidpointModel` binding.
- Added canonical version-2 binary transcripts (`Transcript`, `MHDRLVR\x02`) with internal SHA-256 commitments (zero extra Cargo dependencies) and replay verification via `replay_and_verify` and `replay_and_verify_parallel`.
- Added split-safe seeded `BenchmarkSuite` evaluation (`BenchmarkSuite::evaluate_parallel`), digest-bound report regression comparisons (`compare_suite_reports`), `CurriculumScheduler` with hysteresis and transition generations, and `BaselinePolicy::{ZeroControl, HeuristicClosedLoop}` references.
- Added verifiable `RewardScheme` (`BinaryVerified`, `GatedEfficiency`, `ShapedWithStrictGap`), standardized GRPO and leave-one-out centered RLOO group advantage scoring (`score_group`, `score_group_with_budgets`), and bounded unbiased `pass_at_k`.
- Added dense numeric feature and action codecs (`Observation::to_feature_vector`, `decode_normalized_action`), bounded JSON action parsing, deterministic JSONL stdio session serving (`RlvrSession` and `mhd_rlvr` invoked with no arguments), standalone `mhd_rlvr` `verify`, `verify-batch`, and `benchmark` subcommands, and verifiable `RolloutRecord` JSONL dataset auditing (`audit_rollout_dataset_parallel`).
- Added end-to-end five-family showcase (`examples/rlvr_rollout.rs`), CLI integration tests (`tests/rlvr_cli.rs`), and adversarial boundary corpus tests (`tests/rlvr_corpus.rs`).

### Solver & certification foundations

- Added implicit constrained-transport Hall induction (`hall_ct`, with `HallCtModel` and `HallCtState`) and its live certificates (`hall_ct::certify`).
- Added the `certs`, `replay`, `outward_log` and `simplicial_helicity` modules, and the `branch`, `ode_bridge` and `terminal` checkers under `signed_current_replay::native_ct::helicity`.
- Added `StepReceipt::energy_balance_ceiling`, an outward bound on the exact step balance.
- Added a selectable transverse transfer (`TransverseTransfer`), Anderson coupling (`CouplingWorkspace`, `MhdState::advance_with_anderson`) and `MhdCheckpoint`.
- Added `HallCtState` checkpoint/restore (`HallCtState::checkpoint`, `HallCtState::restore_checkpoint`), prepared resistive coercivity certification (`PreparedHallStep::certify_resistive_coercivity`), and deterministic Fourier spectral summaries (`HallCtState::spectral_summary`, `HallCtSpectrum`).
- Added per-step imposed magnetic induction control (`MhdState::advance_with_induction`, `OwnedMhdState::advance_with_induction`) and owned periodic Stokes-MHD state (`OwnedMhdState`).

## 0.1.0 (2026-12-06)

- Initial release of periodic quasi-static Stokes-Max MHD (`PeriodicMhd3`, `MhdState`, energy ledgers and per-cell Ohmic heating) and the bounded replay checkers in `signed_current_replay`.

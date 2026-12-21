# MHD

`mhd` is a Rust library and shear benchmark for quasi-static magnetohydrodynamics in a three-dimensional periodic box. It advances incompressible Stokes flow in a uniform imposed magnetic field and reports the Ohmic energy allocated to each cell by splitting every face's loss equally between its two endpoint slots. Navier supplies the staggered fluid grid and pressure solve. Max supplies the conducting circuit and steady potential solve. [Quasi-static MHD equations](https://onlinelibrary.wiley.com/doi/full/10.1002/fld.5321)

## Install

Add `mhd = "0.2"` to your dependencies (or install the RLVR CLI/server with `cargo install mhd --bin mhd_rlvr`). The registry release uses `max` 0.1 and `navier` 0.4 with Navier's `simulation` feature, and requires Rust 1.98 or later.

## Run from source

Build with Rust 1.98 or later and sibling source checkouts of Max 0.1.0 in `../max` and Navier 0.4.0 in `../navier`. Navier's `Cargo.toml` specifies the version-addressed Minerva and Vav paths used by its `simulation` feature. Resolve those paths from the Navier checkout.

```sh
cargo run --locked -- 4
```

The command runs four steps of a periodic magnetic shear and writes CSV with time, kinetic energy, Ohmic heat, viscous loss, energy balance and endpoint residuals.

## Library

Build a `PeriodicMhd3` from a Navier `Grid3`, constant positive density and kinematic viscosity, one positive conductivity per face, and a uniform magnetic induction vector. All inputs use SI units. Conductivity and normal velocity follow `Grid3::faces()` in x/y/z blocks. The grid admits at least three cells per axis. Each periodic seam appears once with its native orientation.

Call `PeriodicMhd3::state` with the starting velocity, time and a divergence limit. The resulting `MhdState` borrows the model. `advance` takes a timestep in seconds, `StepLimits`, and a mutable `StepBudget`. It returns a `StepReceipt` with the accepted endpoint's electric solution, measured momentum and divergence residuals, energy ledger and the per-cell Ohmic energy allocation. [Doctested library example](src/lib.rs)

Acceptance installs velocity, kinematic pressure and time together. Refusal or cancellation leaves the installed state intact and charges any native work already spent. The budget covers Stokes trials and endpoint measurements. Potential solves use their own per-solve limit. Cancellation is checked before and after each potential solve, and during the Stokes solve, circuit energy scan and cell heat allocation.

## Discrete step

Let `R` reconstruct all three velocity components on each current face. Its normal component is the native face velocity. By default each transverse component is a four-point average over the two cells' incident faces. Max solves the closed circuit with motional voltage from `R u × B`. The same currents produce the integrated Lorentz forces and Ohmic heat. Each transverse sum rounds once from the stored velocity words. The fluid receives `Rᵀ F / (ρV)` as acceleration, with each transpose row divided by the exact product of the stored density and cell volume before rounding. The model admits a mass product whose binary64 projection is positive and finite. Each cell rounds its half of the timestep times the exact sum of its incident Ohmic face powers.

Use `model.with_transverse_transfer(TransverseTransfer::OrientedQuadratic)`
before creating a state to select a signed nine-point tensor rule and its
force transpose. The one-dimensional weights are `(-1, 6, 3)/8` toward the
half step. This preserves magnetic damping in the [alternating shear
test](tests/coupling.rs). It breaks reflection symmetry and can overshoot
the input range. A nonfinite result refuses the step. The [projected heat
bound](proofs/Mhd/Joule/ResolvedShear.lean) applies to a unit grid with
constant material, y-directed field and z-independent z velocity.

Navier solves backward Euler with each proposed Lorentz load. The coupling then solves the circuit at the trial velocity and measures the momentum residual with that endpoint's own load. An accepted step meets the fluid and current tolerances and bounds the measured signed defects in force transfer, heat transfer, closed-circuit electromagnetic work and full energy balance. The full balance adds the kinetic energy change, backward-Euler temporal loss, viscous loss and the Ohmic heat allocated to cells. The ledger reports pressure, momentum and current residual work separately.

Strong Lorentz coupling can require a smaller timestep for Picard convergence.
For an alternative, allocate `CouplingWorkspace::for_model(&model, 8)?` and
call `state.advance_with_anderson(dt, limits, &mut workspace, &mut budget)?`.
This starts with zero load and accelerates the measured acceleration residual
with a bounded history. Each trial performs one Stokes solve and one potential
solve. At depth d the reusable workspace holds 2d + 4 binary64 values per face.
History resets between calls. The trial limit and depth bound the extra vector
operations separately from native work credits. Initial damping uses the scale
of the source velocity. It offers no convergence guarantee.

The full-step energy gate compares the exact balance of the stored velocities, native diffusion coefficients, cell volume, timestep, density and allocated cell heats to the joule limit. Navier applies density before rounding both kinetic energies, temporal and viscous losses, force work, pressure work and momentum residual work. Pressure and momentum work use the candidate’s measured binary64 divergence and momentum rows. The receipt rounds the full balance and the sum of allocated cell heats separately to binary64. The electromagnetic gate sums the stored signed mechanical and Ohmic face powers and multiplies by the timestep exactly before comparing with the joule limit. The circuit heat and Lorentz work each round once after time integration of the corresponding stored face powers. Heat and force transfer compare those projections with the allocated heat and native work. Field-error bounds require separate residual and rounding certificates.

## Implicit Hall induction

The separate [Hall CT runtime](src/hall_ct.rs) advances face flux on a periodic
rectangular mesh. The default iteration is Picard. To use matrix-free Newton
corrections, allocate `HallCtWorkspace::for_model_with_newton(&model, 8)?` and
pass it to the same `prepare` or `advance` call. One bounded GMRES cycle per
trial uses the analytic Hall and resistive derivative and a right inverse for
a uniform background. The [Fourier solve](src/hall_ct/solver/whistler.rs)
retains staggered phases, the averaging stencil and the longitudinal mode.
FFT plans are built once by RustFFT. The extra workspace costs 192 + 24d bytes
per site at Krylov dimension d, plus transform plans and line scratch.

The binary64 proposals can stall or overflow. Acceptance always uses the native
scaled Faraday, divergence and energy checks. Solver convergence alone establishes
neither branch identity nor temporal accuracy. The [stiff comparison](examples/hall_stiff.rs)
reports discrete residuals and elapsed time excluding setup on increasingly
large boxes at fixed spacing. Logical work credits include FFT levels and
orthogonalization. They are not measurements of elapsed time.

```sh
cargo run --release --locked --example hall_stiff
```

For isolated material inclusions, use
`HallCtWorkspace::for_model_with_newton_background(&model, 3, k0)?` with
the surrounding signed Hall coefficient. This keeps a single large
coefficient from shifting the Fourier inverse across the whole grid.
The Jacobian and acceptance checks retain the actual material. The original
Newton constructor still averages the product of coefficient and field.

For a uniform field and pure Hall, changing s sites adds rank at most 2s.
With an exact reference inverse the first 2s + 1 Krylov vectors suffice for
the [linear solve](proofs/Mhd/Hall/HallDefectRank.lean). Rounding and
nonlinear corrections can require more work. Compare the two references with
`cargo run --release --locked --example hall_inclusion`.

For unforced pure Hall, call `step.certify_frozen(criterion, &mut budget)?`
on a prepared step. Success returns the transition and an error bound before
commit. Refusal drops the candidate. `FrozenCriterion::InitialFluctuation`
checks uniqueness along the entire branch from zero. Its sufficient factor
depends on the fluctuation around a constant guide. `MidpointCurrent` uses
the accepted trial's gathered current and bounds a single step, even when
the initial fluctuation test is inconclusive. Both use the full Faraday
defect to bound unweighted endpoint field error in tesla. The
[Lean proofs](proofs/Mhd/Hall/HallFrozenStencil.lean) assume valid numerical
enclosures. The Rust stencil and outward rounding remain trusted.

For smooth currents on refined meshes, `step.certify_directional(&mut budget)?`
tests how fast the coefficient-weighted current varies. Two billed grid passes
reuse existing scratch and sum the squared defect on individual faces. The
[integer sum](proofs/Mhd/Bridges/HallSquare.lean) is verified through Aeneas.
The [endpoint theorem](proofs/Mhd/Bridges/HallDirectional.lean) assumes valid
floating-point enclosures. It gives uniqueness at this step only. The defect
tolerance can still tighten with refinement. Compare the two midpoint tests
on a fixed physical cube with `cargo run --release --locked --example hall_refinement`.

To check **local time accuracy**, call
`step.certify_temporal(max_error_tesla, &mut budget)?` before commit. The
limit bounds the unweighted Euclidean distance from the candidate to the
continuous-time pure-Hall solution on the same grid, starting at the installed
field for the requested duration. The check requires zero forcing and
resistivity, reuses workspace buffers and costs 51 site passes. Refusal
drops the trial, so a caller can retry with a shorter duration.
It excludes accumulated and spatial error.

The [four-site wave](examples/hall_temporal.rs) has a step with exactly zero
Faraday residual and more than 0.02 T of time error. Run
`cargo run --release --locked --example hall_temporal` to compare the
[exact rotation](proofs/Mhd/Hall/HallTemporalWhistler.lean) with the
[certified bound](proofs/Mhd/Bridges/HallTemporal.lean). The comparison
assumes valid floating-point enclosures of the native stencils and scalar bounds.

For a **multi-step wave comparison**, start a
[`WaveRun`](src/hall_ct/certify/wave.rs) with registered material moments,
reference point samples and an initial energy bound. Each unforced pure-Hall
step measures the transverse field against a positive layered reference
taking the same midpoint steps. The run reports spatial, initial, accumulated
residual and final observation errors in T √m. A step exceeding the requested
bound leaves both the state and the error history intact. The comparison
assumes valid physical inputs and numerical enclosures. It excludes the
time error of the reference midpoint scheme. Run the heterogeneous example
with `cargo test --locked --doc wave`. [Proof and assumptions](proofs/README.md#inexact-midpoint-trajectories)

For a link with measured dynamic response, [`pencil::complete`](src/certs/hall/pencil.rs)
certifies a positive local mass with one internal amplitude. It keeps
the signed coupling that scalar compliance misses. With two measured
loads, [`pencil::complete_pair`](proofs/README.md#two-internal-amplitudes)
retains the signed bubble coupling and certifies the four-coordinate mass.
Both local models leave `WaveRun` and its restart state unchanged.
Use [`resonance::orientation`](proofs/README.md#resonant-orientation-words)
to generate reflected test layers on arbitrary grids with more than four
cells per carrier period.

For signed Hall reversals, [`reversal::certify`](src/certs/hall/reversal.rs)
checks a bound on the joint reconstruction error of a visible wave and
its companion. For incident data (1,0), `reversal::quarter_turn` takes
just the two squared column bounds and encloses the full field error
through a quarter turn and the terminal loss of squared norm.
For the four registered sharp and ramp profiles, `reversal::graded_quarter`
selects the orbit and both bounds. The [graded integration proof](proofs/README.md#graded-cell-integration)
checks them on the exact cell. The physical interpretation requires a
contractive realization of the generator and a loss balance. A vanishing
visible signal alone cannot distinguish reversible transfer from physical loss.

For partial records, [`omission::certify`](src/certs/hall/omission.rs)
checks a tolerance for scalar loss since restart. Subtract modeled retained
survival from its exact rational offset. This requires exact masses and
[window bounds](proofs/README.md#loss-from-a-partial-record) on the model,
coupling and omitted survival. Keep the full state to continue the wave.

## RLVR environment

The [`rlvr`](src/rlvr.rs) module turns `mhd`'s Hall-CT and owned 3D periodic
Stokes-MHD (`OwnedMhdState`) runtimes together with their formal certificates
into a deterministic Reinforcement Learning with Verifiable Rewards (RLVR)
environment with zero extra Cargo dependencies. Every transition separates hard
soundness, certificate, safety, and budget gates (`GateReport`) from continuous
task metrics (`ObjectiveScore`), and rolls back physical state atomically on any
refusal while retaining billed logical work credits. Non-cancelled episodes on
canonical seeded tasks export a version-2 SHA-256 `Transcript` (`MHDRLVR\x02`,
whose binary encoding requires finite action values) that replays hermetically
via `replay_and_verify` and `replay_and_verify_parallel`.

| Task family (`TaskKind`) | Backend | Control action | Formal / physical gate | Failure mode caught |
| --- | --- | --- | --- | --- |
| `AdaptiveWhistler` | Pure-Hall CT | Timestep, solver (`Picard` / `Anderson` / `Newton` / `NewtonBackground`), relaxation | `certify_temporal` + `certify_frozen` pre-commit | Temporal reward hacking (zero Faraday residual with large ODE error) |
| `ResistiveControl` | Resistive Hall CT | Sinusoidal `CoilDrive` modes, timestep, solver | `certify_resistive_coercivity` + outward-rounded peak edge-current safety bound | Unstable Hall shear or over-current coil spikes |
| `BranchWitnessSynthesis` | Pure-Hall CT | Continuation slab count + terminal point attachment | Tier-1 `certify_midpoint_branch` | Under-resolved continuation slabs or seam-radius failure |
| `MaterialWaveDesign` | Layered Hall CT | Per-cell Hall coefficient profile + timestep | Multi-step `WaveRun` field and defect bounds | Mismatched material profiles failing wave reconstruction |
| `StokesShearControl` | Periodic 3D Stokes-MHD | Per-step 3-axis imposed induction, timestep, Anderson depth | Exact `BigInt` coupled energy closure, exact cumulative Ohmic heat, per-cell thermal hotspot cap, optional Tier-1 `MidpointModel` binding | Thermal hotspots, work-balance violations, or unverified braking |

Training, evaluation, and auditing primitives built into `mhd::rlvr`:

- **Branching & dense codecs:** `VecEnv::fork_group` branches sibling rollouts sharing `Arc` models for deterministic parallel stepping; `Observation::to_feature_vector` and `decode_normalized_action` provide dense numeric tensor codecs; `BaselinePolicy` supplies `ZeroControl` and `HeuristicClosedLoop` references across all five families.
- **Anti-reward-hacking scoring & GRPO/RLOO:** `RewardScheme` (`BinaryVerified`, `GatedEfficiency`, `ShapedWithStrictGap`) enforces a strict `>= 0.5` dominance gap between verified (`[1.0, 2.0]`) and unverified (`[0.0, 0.5]`) episodes; `score_group` computes standardized GRPO advantages, leave-one-out centered RLOO advantages, and bounded unbiased `pass_at_k`.
- **Split-safe evaluation, curriculum, and A/B regression gating:** `EvalSplit::{Train, Validation, Test}` derives top-2-bit disjoint seeds via `derive_split_seed`; `BenchmarkSuite::evaluate_parallel` emits SHA-256 digest-bound `SuiteReport`s; `compare_suite_reports` checks paired gains, regressions, and jointly verified credit ratios; `CurriculumScheduler` tracks integer-exact `Easy -> Medium -> Hard` progression with hysteresis and transition generations.
- **Zero-trust dataset auditing & JSONL stdio server:** `RolloutRecord` parses and stores JSONL rollout records (performing structural and header checks), while `audit_rollout_dataset_parallel` independently replays them to verify digests and reject forged verdicts; `RlvrSession` (protocol v2, 21 commands) and the `mhd_rlvr` binary expose bounded JSONL stdio serving plus standalone `verify`, `verify-batch`, and `benchmark` subcommands.

### Reference baseline (`EvalSplit::Test`, 2 episodes per family)

Reproduce with `cargo run --release --locked --bin mhd_rlvr -- benchmark --split test --difficulty <easy|medium|hard> --episodes 2 --policy <zero_control|heuristic_closed_loop> --threads 4`:

| Difficulty | `zero_control` | `heuristic_closed_loop` | `zero_control` digest prefix | `heuristic_closed_loop` digest prefix |
| --- | --- | --- | --- | --- |
| `easy` | 5/10 (50%, 125,456 credits) | 10/10 (100%, 73,360 credits) | `71368cdee078a28e` | `55829dab4a5bc02b` |
| `medium` | 4/10 (40%, 287,136 credits) | 10/10 (100%, 397,712 credits) | `0478961072c2a969` | `78be05f4e003db69` |
| `hard` | 4/10 (40%, 554,912 credits) | 10/10 (100%, 963,456 credits) | `2c4c87f1816af5e2` | `9350f1d61c81cbfb` |

### Quickstart commands

```sh
# End-to-end 5-family CSV rollout showcase + JSON SuiteReport on stderr
cargo run --release --locked --example rlvr_rollout

# Bounded JSONL stdio RLVR server (protocol v2)
cargo run --release --locked --bin mhd_rlvr

# Standalone hermetic transcript and JSONL dataset auditors
cargo run --release --locked --bin mhd_rlvr -- verify --hex -
cargo run --release --locked --bin mhd_rlvr -- verify-batch --jsonl --threads 4 -

# Parallel split-safe baseline benchmark
cargo run --release --locked --bin mhd_rlvr -- benchmark --split test --difficulty easy --episodes 2 --threads 4
```

## Verification

Run `cargo test --locked` for the Rust suite and the library doctest. The Rust suite checks periodic seams, force and work pairing, analytic shear damping, endpoint potential and heat, and rollback after refused steps.

The crates.io package includes the Rust sources, tests and finite-volume fixture. In the source checkout, `merci verify run default --repo-root .` runs the hygiene and Rust checks, verifies the extractions, and builds the Lean transfer and energy proofs. Use `merci verify run inventory --repo-root .` for proof coverage and fixture agreement (Python 3.11+). Use `merci verify run replay helicity-replay restart-replay --repo-root .` for the three replay suites or `merci verify run --all --repo-root .` for all suites, including pressure and independent frontier proofs. The pinned tools and commands are in `proofs/README.md`. The exact models also cover Joule damping, current reconstruction, endpoint error bounds and coupled block spectra. [Proof assumptions and scope](proofs/README.md)

Review the files that ship with `cargo package --list`.

## License

AGPL-3.0-only. The package includes the full text in `LICENSE`.

# navier-env

Verifiable RLVR (Reinforcement Learning with Verifiable Rewards) environments, procedural task generators, work-metered reward graders, and parallel batch verifiers built on `hce` and Navier's exact checkers.

```toml
[dependencies]
navier-env = { version = "0.2", features = ["certificates"] }
```

`film` is the default environment. The other five domains need the `certificates` feature, which is off by default. Task ids, seeds, and prices are the same with and without it.

## Quick Start

`unit_sign` needs `certificates`:

```rust
use navier_env::{
    BinaryVerdictGrader, DatasetSplit, Difficulty, Environment, EnvironmentDomain, UnitSignEnv,
    UnitSignEnvConfig, generate_unit_sign_task, reference_unit_sign_action, split_seed,
};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let seed = split_seed(DatasetSplit::Test, EnvironmentDomain::UnitSign, 0);
    let task = generate_unit_sign_task(seed, Difficulty::Easy).task;
    let mut env = UnitSignEnv::new(task, UnitSignEnvConfig::default());

    let action = reference_unit_sign_action(seed, Difficulty::Easy).expect("a reference solution");
    let step = env.step(action);
    let graded = BinaryVerdictGrader::new(1.0, 0.0)?.grade_for_task(
        env.task_id(),
        &step.verdict,
        env.usage(),
        env.budget(),
    );
    assert_eq!(graded.reward, 1.0);
    Ok(())
}
```

## Six Exact RLVR Domains

| Domain | Rust Environment | Grader | Verification Surface |
| --- | --- | --- | --- |
| `unit_sign` | `UnitSignEnv` | `BinaryVerdictGrader` | Lean-verified dyadic Bernstein subdivision, weighted SOS, point and bracket refutations; untrusted metered leaf probe |
| `action` | `ActionEnv` | `ActionGapGrader` | Exact rational optimal-control primal/dual brackets with a continuous gap reward, monotone at fixed work usage |
| `film` | `FilmEnv` | `BinaryVerdictGrader` | Exact integer-conserved control of a discrete drop model with transactional speculative `probe` lookahead |
| `residue_sign` | `ResidueSignEnv` | `BinaryVerdictGrader` | Exact Chinese Remainder Theorem (CRT) rational sum sign certification |
| `observation` | `ObservationEnv` | `BinaryVerdictGrader` | Exact stationary Markov-chain variance envelope certification |
| `barrier` | `BarrierEnv` | `BarrierWidthGrader` | Exact finite checks of moving-sphere cumulative barriers (the PDE enclosure assumes a continuum comparison theorem), task-bound `CertifiedBarrierInterval` receipts, metered `ProposeStartup` probe (off by default) |

## Core Invariants

Every environment in `navier-env` enforces four guarantees:

1. **Canonical task binding:** Settled receipts carry the `CanonicalId` of their task (for `action`, the bracket carries the model's `CanonicalId` while `target_gap` governs settlement). Grade external verdicts through `BinaryVerdictGrader::grade_for_task`, `ActionGapGrader::grade_for_task`, or `BarrierWidthGrader::grade_receipt_for_task`, which award zero reward to a receipt for another task (for `action`, another model: tasks that differ only in `target_gap` share bracket rewards); unbound grading entry points skip the task-ID check.
2. **Exact logical work metering:** Every step of a running episode goes through `hce::Owner` and `WorkMeter`; refused and cancelled attempts retain all spent work. A settled or truncated episode refuses further steps without charging work or moving the owner's counters.
3. **Cheap deterministic branching:** Environments implement `Clone` (`fork`) over immutable shared task specs so tree-search and group-rollout trainers can branch from any prefix.
4. **Separation of verification and reward policy:** Environments emit exact `Verdict` outcomes and typed refusal diagnostics; separate pure graders map verified outcomes and work usage into scalar rewards.

## Disjoint Train / Validation / Test Seeding

`split_seed(split, domain, index)` separates `train`, `validation`, and `test` seed streams into bit-packed lanes that are disjoint for in-range indices:

- `unit_sign`, `action`, `film`, `residue_sign`, `observation`: injective for `index in [0, 2^60 - 1]`.
- `barrier`: lane `15` with an explicit split sub-tag, injective for `index in [0, 2^58 - 1]`.

Use `try_split_seed` to reject out-of-range indices past `EnvironmentDomain::max_split_index` (`split_seed` does not check and can alias into another lane). Because small generator families can produce identical tasks from distinct seeds, always deduplicate held-out splits by `CanonicalId`.

## Python RLVR Toolkit (`navier.rlvr`)

The [`navier`](https://pypi.org/project/navier/) Python package bundles Rust batch verification that releases the GIL with a zero-dependency RLVR training and evaluation stack in `navier.rlvr`:

- `codec`: exact-arithmetic prompt formatting and JSON parsing that rejects floats, `NaN`/`Infinity`, and oversized payloads under normalization budgets.
- `curriculum`: round-robin `CurriculumSampler` with `task_id_hex` deduplication and explicit exclusion sets.
- `grpo`: GRPO, RLOO, and Dr. GRPO group scoring over parallel off-GIL Rust verification.
- `rollout` & `audit`: multi-turn interactive rollouts with atomic JSONL trajectory ledgers and zero-trust full-replay auditing (pass `expected_allow_probe` to pin the probe setting, which is otherwise read from the record).
- `adapters`: drop-in HuggingFace TRL (`NavierRewardFunction`) and `verl` (`verl_compute_score`) reward scorers.
- `datasets`: atomic TRL and `verl` JSONL exports with lossless decimal-string `u64` seeds; `export_train_val_test_splits` keeps the splits task-disjoint and writes a SHA-256 manifest.
- `eval` & `search`: multi-domain benchmark harness, `pass_at_k` estimator, and `ForkingRolloutTree`.
- CLI (`python -m navier.rlvr`): `export-splits`, `eval-baseline`, and `audit`.

## Release builds

The Lean captures of the certificate kernels assume checked integer arithmetic. Cargo does not pass that setting on to dependents, so set it in the workspace that builds your binary:

```toml
[profile.release]
overflow-checks = true
```

Keep the default `panic = "unwind"` as well.

## Upgrading from 0.1

- `film` is the only environment without features. Enable `certificates` for the other five.
- The verifier types, such as `WorkBudget`, `Verdict` and `CanonicalId`, come from [`hce`](https://crates.io/crates/hce) 0.1.1 and no longer from `navier-core`. Code that names them needs `hce` as a dependency.

## License

Licensed under `AGPL-3.0-only`.

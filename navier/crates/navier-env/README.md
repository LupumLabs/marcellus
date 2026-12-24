# navier-env

Verifiable RLVR (Reinforcement Learning with Verifiable Rewards) environments,
seeded procedural task generators, exact work-metered graders, and parallel
batch verifiers built on `navier-core` and Navier's exact checkers.

## Core Invariants

Every environment in `navier-env` enforces four invariants:

1. **Canonical task binding**: every settled receipt carries the `CanonicalId`
   of its task, except that an `action` bracket carries the id of the model it
   bounds, since `target_gap` decides settlement and not the bracket. Verdicts
   from outside the assigned episode must be graded through
   `BinaryVerdictGrader::grade_for_task`, `ActionGapGrader::grade_for_task`, or
   `BarrierWidthGrader::grade_receipt_for_task`, which pay nothing for a foreign
   receipt; the unbound entry points do not check the task.
2. **Exact logical work metering**: every turn runs through `navier_core::Owner`
   and `WorkMeter`; refused and cancelled attempts retain spent work.
3. **Cheap deterministic branching**: environments implement `Clone` (`fork`)
   with immutable shared task specifications so tree-search and group-rollout
   trainers can branch from any committed prefix.
4. **Separation of verifier and reward policy**: environments emit exact
   `Verdict` outcomes and structured refusal diagnostics; separate pure graders
   map verified outcomes and work usage into scalar rewards.

## Environments (6 Exact Domains)

| Domain | Rust Environment | Grader | Verification Surface |
| --- | --- | --- | --- |
| `unit_sign` | `UnitSignEnv` | `BinaryVerdictGrader` | Lean-verified dyadic Bernstein subdivision, weighted SOS, point and bracket refutations, metered leaf probe |
| `action` | `ActionEnv` | `ActionGapGrader` | Exact rational optimal-control primal/dual brackets with monotone continuous gap reward |
| `film` | `FilmEnv` | `BinaryVerdictGrader` | Exact integer-conserved physical control with transactional speculative `probe` lookahead |
| `residue_sign` | `ResidueSignEnv` | `BinaryVerdictGrader` | Exact Chinese Remainder Theorem (CRT) rational sum sign certification |
| `observation` | `ObservationEnv` | `BinaryVerdictGrader` | Exact stationary Markov-chain variance envelope certification |
| `barrier` | `BarrierEnv` | `BarrierWidthGrader` | Moving-sphere PDE cumulative barrier enclosures, task-bound `CertifiedBarrierInterval` receipts, metered `ProposeStartup` probe |

## One Episode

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

## Disjoint Train/Validation/Test Seeding

`split_seed(split, domain, index)` deterministically separates `train`,
`validation`, and `test` seed streams via injective bit-packed lanes:

- Five legacy domains (`unit_sign`, `action`, `film`, `residue_sign`,
  `observation`): injective over `index in [0, 2^60 - 1]`.
- `barrier`: lane `15` with explicit split sub-tag, injective over
  `index in [0, 2^58 - 1]`.

`try_split_seed` rejects an index past `EnvironmentDomain::max_split_index`;
`split_seed` does not, and there the seed aliases another lane.

Seeds are disjoint, tasks need not be: small generator families can draw the
same task from two splits. Deduplicate held-out sets by task id.

## Python RLVR Toolkit (`navier.rlvr`)

The Python package exposes GIL-free Rust batch verification alongside a
zero-dependency RLVR training and evaluation stack in `navier.rlvr`:

- `codec`: exact-arithmetic prompt rendering and strict JSON parser rejecting
  floats, `NaN`/`Infinity`, and oversized payloads, while metering
  shared-reference Python inputs against cumulative normalization budgets.
- `curriculum`: round-robin `CurriculumSampler` with canonical `task_id_hex`
  deduplication and explicit exclusion sets.
- `grpo`: parallel off-GIL GRPO, RLOO, and Dr. GRPO group scoring.
- `rollout` & `audit`: multi-turn interactive rollouts with atomic JSONL
  trajectory ledgers and zero-trust full-replay auditing.
- `adapters`: drop-in HuggingFace TRL (`NavierRewardFunction`) and `verl`
  (`verl_compute_score`) zero-trust reward scorers.
- `datasets`: atomically published, strictly disjoint TRL and `verl` JSONL
  splits with lossless decimal-string `u64` seeds and SHA-256 manifests.
- `eval` & `search`: multi-domain evaluation harness with exact rational
  `pass@k`, private-snapshot bound ledger audits, and `ForkingRolloutTree`.
- CLI (`python -m navier.rlvr`): `export-splits`, `eval-baseline`, and `audit`.

Licensed under `AGPL-3.0-only`.

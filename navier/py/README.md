# Navier (Python)

CPython bindings for `navier`, `navier-arith`, `navier-action`, and
`navier-env`, together with the zero-dependency `navier.rlvr` toolkit for
Reinforcement Learning with Verifiable Rewards (RLVR).

Includes:

- Conservative periodic transport and 2D Cartesian diffusion/projection operators
- Charon/Aeneas exact unit-interval polynomial sign replay (`unit_sign`) and
  fixed-width 256-bit homogeneous Bernstein kernels (`hom_poly`)
- Six exact-arithmetic, work-metered, forkable RLVR environments (`unit_sign`,
  `action`, `film`, `residue_sign`, `observation`, `barrier`) with GIL-free
  parallel Rust batch verifiers
- High-level `navier.rlvr` toolkit: exact JSON codec, disjoint split curriculum
  sampler, GRPO/RLOO/Dr. GRPO scorer, multi-turn interactive rollout engine,
  zero-trust JSONL trajectory auditor, HuggingFace TRL (`NavierRewardFunction`)
  and `verl` (`verl_compute_score`) reward adapters, atomic TRL/`verl` dataset
  exporters, multi-domain benchmark harness with exact `pass@k`, forking tree
  search, and the `python -m navier.rlvr` CLI

## Six Domains in Two Minutes

```sh
pip install navier
```

The wheel is for macOS on arm64. Elsewhere `pip` builds the source archive,
which takes a few minutes and needs a C linker. The build uses the `cargo` on
`PATH`, which must be 1.98 or newer, and fetches Rust if there is none.

Save as `rollout.py`:

```python
from navier import reference_action_steps, reference_observation_action
from navier.rlvr import (
    ALL_DOMAINS,
    generate_task_spec,
    run_interactive_episode,
    write_trajectories_jsonl,
)
from navier.rlvr.__main__ import baseline_prompt_policy

# The baseline sees only the prompt and the feedback. These two domains need a
# real solver, so replay their reference solutions instead.
references = {"action": reference_action_steps, "observation": reference_observation_action}

episodes = []
for domain in ALL_DOMAINS:
    spec = generate_task_spec(domain, "test", "easy", 7)

    def policy(prompt, history):
        if domain in references:
            return references[domain](spec.seed, spec.difficulty)
        return baseline_prompt_policy(prompt, history)

    episode = run_interactive_episode(spec, policy)
    print(f"{domain:12} settled={episode.settled} reward={episode.reward:.4f}")
    episodes.append(episode)

write_trajectories_jsonl("rollout.jsonl", episodes)
```

Run it, then replay every recorded action from scratch:

```sh
python rollout.py
python -m navier.rlvr audit rollout.jsonl
```

```text
unit_sign    settled=True reward=1.0000
action       settled=True reward=0.4462
film         settled=True reward=1.0000
residue_sign settled=True reward=1.0000
observation  settled=True reward=1.0000
barrier      settled=True reward=0.2500
Navier RLVR audit (rollout.jsonl): 6 passed, 0 failed (total=6)
```

`action` and `barrier` pay by the width of the certified bracket, so a settled
episode can earn less than 1.

The audit holds every record to its domain's default budget. For a ledger played
under another, pass `--expect-budget READ_WORDS ROUNDS ACTIONS`. Audit with the
`navier` version and the Python minor version that wrote the ledger: limits can
widen, and recorded feedback on malformed JSON quotes the interpreter's message.

## RLVR Environments (6 Exact Domains)

Every environment enforces canonical task binding (`task_id_hex`), monotonic
logical work metering (`WorkBudget` / `WorkUsage`), cheap deterministic
`env.fork()` branching, and separation between exact verification and scalar
grading:

| Domain | Environment | Grader | Verification Surface |
| --- | --- | --- | --- |
| `unit_sign` | `UnitSignEnv` | `BinaryVerdictGrader` | Lean-verified dyadic Bernstein subdivision, weighted SOS, point/bracket refutations, metered leaf probe |
| `action` | `ActionEnv` | `ActionGapGrader` | Exact rational optimal-control primal/dual brackets with monotone gap reward |
| `film` | `FilmEnv` | `BinaryVerdictGrader` | Exact integer-conserved physical control with transactional `probe` lookahead |
| `residue_sign` | `ResidueSignEnv` | `BinaryVerdictGrader` | Exact Chinese Remainder Theorem (CRT) rational sum sign certification |
| `observation` | `ObservationEnv` | `BinaryVerdictGrader` | Exact stationary Markov-chain variance envelope certification |
| `barrier` | `BarrierEnv` | `BarrierWidthGrader` | Moving-sphere PDE cumulative barrier enclosures, task-bound receipts, metered startup probe |

## Quick Start: RLVR CLI, TRL, and `verl`

Export strictly disjoint `train`, `validation`, and `test` splits (in TRL or
`verl` JSONL format with lossless base-10 string `u64` seeds and SHA-256
manifests), evaluate the exported held-out `test` split against a zero-cheat
prompt-only baseline while excluding `train`/`validation` IDs, and audit the
resulting trajectory ledger from scratch:

```sh
python -m navier.rlvr export-splits --output-dir ./rlvr_ds --train 60 --val 18 --test 18 --format verl
gen_id=$(python -c 'import json; print(json.load(open("./rlvr_ds/manifest.json"))["generation"])')
python -m navier.rlvr eval-baseline --split test \
  --dataset-path "./rlvr_ds/generations/$gen_id/test.jsonl" \
  --exclude-jsonl "./rlvr_ds/generations/$gen_id/train.jsonl" \
  --exclude-jsonl "./rlvr_ds/generations/$gen_id/validation.jsonl" \
  --ledger ./eval.jsonl
python -m navier.rlvr audit ./eval.jsonl
```

Wire Navier directly into HuggingFace TRL (`GRPOTrainer`) or `verl`:

```python
from navier import ActionGapGrader, BarrierWidthGrader, BinaryVerdictGrader
from navier.rlvr import NavierRewardFunction, verl_compute_score

# Drop-in reward callable for TRL GRPOTrainer(reward_funcs=[reward_fn])
reward_fn = NavierRewardFunction(
    grader=BinaryVerdictGrader(settled_reward=1.0),
    action_grader=ActionGapGrader(),
    barrier_grader=BarrierWidthGrader(),
)

# Drop-in compute_score for verl reward managers
# result = verl_compute_score(data_source, solution_str, ground_truth, extra_info=extra_info)
```

See `examples/rlvr_trl_verl_quickstart.py` and `examples/rlvr_benchmark.py` in
the source distribution for complete runnable demos.

## Core Simulation and Certificate Kernels

A source checkout builds on its own. Build and test it with `uv`:

```sh
cd py
uv run --no-editable --reinstall-package navier --with pytest pytest
```

```python
from navier import HomPoly, PeriodicTransport, propose_unit_sign_leaves, verify_unit_sign

transport = PeriodicTransport(8, 1.0, 0.01, 0.2)
evolved = transport.evolve([1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0], 0.1)
assert abs(sum(evolved) - 1.0) < 1e-12

# Polynomials use ascending monomial order: [1, 1, 2] represents 1 + u + 2*u^2 on [0, 1].
leaves = propose_unit_sign_leaves([1, 1, 2])
res = verify_unit_sign(
    "positive",
    [1, 1, 2],
    scale=1,
    left_order=0,
    right_order=0,
    root=[1],
    factor=[1, 1, 2],
    leaves=leaves,
)
assert res.ok

poly = HomPoly([2, 1])
assert poly.controls_positive() == (True, "ok")
```

## Build Distributions

Use Rust 1.98.0 (via `RUSTUP_TOOLCHAIN=1.98.0` so release wheels match the
bundled Rust 1.98.0 native runtime notices in `THIRD-PARTY-NOTICES.txt`; update
`THIRD-PARTY-NOTICES.txt` when changing the release toolchain), a standard GIL
build of CPython 3.10 or newer, and `uv`. Run from `py/`:

```sh
export RUSTUP_TOOLCHAIN=1.98.0
uv build --sdist --wheel --python 3.10 -C 'maturin.build-args=--compatibility pypi'
uv venv --python 3.10 .venv-dist
uv pip install --python .venv-dist/bin/python --no-index --find-links dist --only-binary navier navier==0.4.1
uv run --python .venv-dist/bin/python --with pytest --no-project pytest tests
uvx --from twine twine check --strict dist/*.tar.gz dist/*.whl
```

`navier` and its workspace crates are licensed under AGPL-3.0-only (see `LICENSE.txt`).
`THIRD-PARTY-NOTICES.txt` records the upstream license notices for locked Rust
dependencies and native runtime components.

## Runtime Notes

Imports in a subinterpreter raise `ImportError`. If Navier registered its
finalization guard before CPython finalized, imports also raise `ImportError`
after restarting CPython in the same process.

`unit_sign` certificate proposal, replay, and refutation kernels, as well as
RLVR parallel batch verifiers, execute on dedicated 2 MiB native worker stacks
while releasing the GIL, so calling them from small-stack Python worker threads
does not overflow the caller thread's stack.

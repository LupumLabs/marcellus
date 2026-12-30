# Navier for Python

Simulate a 2D or 3D incompressible flow, measure a heat flux or restart a
run with more workers. Try the [channel](#measure-a-channel-flow), [cavity](#incompressible-flow),
[heated channel](#forcing-and-heating) or [sampling example](#sampling-a-flow).
The same package includes CPython bindings for the checked operators and
the zero-dependency `navier.rlvr` toolkit for Reinforcement Learning with
Verifiable Rewards (RLVR).

## Measure a channel flow

With `navier` installed, compare three resolutions at the same Reynolds
number. The channel is periodic along x with stationary walls one unit
apart. The solver chooses the step size and stops at time 32.

```python
from navier.flow import Flow

for ny in (4, 8, 16):
    flow = Flow.plane_poiseuille([2 * ny, ny], reynolds=10, aspect=2)
    flow.run_until(32, cfl=0.8)
    print(f"{ny} layers, mean speed {flow.bulk_velocity()[0]:.6f}")
```

The three means are 0.750000, 0.687500 and 0.671875. Compare them with
`2/3`, the mean of the steady parabola `4y(1-y)`. Each doubling of the
resolution cuts the error by a factor of four. To switch off the drive
and measure the decay, [branch the flow](#branch-a-warm-flow).

## What you can run

- **Incompressible flow** supports no-slip, free-slip and periodic boundaries,
  immersed bodies, buoyancy, sampled forces and sources. Save a checkpoint
  or export a time series for ParaView.
- **Fluid & exact-arithmetic kernels** include conservative periodic transport, 2D Cartesian diffusion and Hodge projection, Lean-verified unit-interval polynomial sign replay (`unit_sign`), and fixed-width 256-bit homogeneous Bernstein kernels (`hom_poly`).
- **Six exact RLVR environments** provide work-metered, forkable `unit_sign`, `action`, `film`, `residue_sign`, `observation`, and `barrier` environments with parallel Rust batch verifiers that release the GIL.
- **The `navier.rlvr` toolkit** includes an exact-arithmetic JSON codec that rejects floats, curriculum sampler with disjoint seed streams per split (pass `exclude_task_ids` to keep tasks disjoint too), GRPO/RLOO/Dr. GRPO group scoring, interactive rollout engine, zero-trust JSONL trajectory auditor, HuggingFace TRL (`NavierRewardFunction`) and `verl` (`verl_compute_score`) reward adapters, atomic dataset exporters, benchmark harness, `pass_at_k` estimator, forking rollout tree, and the `python -m navier.rlvr` CLI.

## Install & Run All Six Domains in Two Minutes

```sh
pip install navier
```

Prebuilt wheels ship for macOS on Apple silicon. On other platforms, `pip` compiles from the source archive (requires a C linker and Rust 1.98 or later; the build uses `cargo` on `PATH`).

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

# The prompt-only baseline handles four domains directly; replay reference
# solutions for `action` and `observation`, which require a real solver.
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

Run it, then replay every recorded action from scratch with the zero-trust auditor:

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

`action` and `barrier` reward by certified bracket width, so a settled episode can earn less than `1.0`. The auditor checks each record against the domain's default budget (pass `--expect-budget READ_WORDS ROUNDS ACTIONS` for custom budgets, and `--expect-allow-probe false` to refuse records that allowed probes) and should run under the same `navier` and Python minor versions that wrote the ledger.

## Six Exact RLVR Environments

Every environment enforces canonical task binding (`task_id_hex`), monotonic logical work metering (`WorkBudget` / `WorkUsage`), cheap deterministic `env.fork()` branching, and strict separation between verification and reward grading:

| Domain | Environment | Grader | Verification Surface |
| --- | --- | --- | --- |
| `unit_sign` | `UnitSignEnv` | `BinaryVerdictGrader` | Lean-verified dyadic Bernstein subdivision, weighted SOS, point/bracket refutations; untrusted metered leaf probe |
| `action` | `ActionEnv` | `ActionGapGrader` | Exact rational optimal-control primal/dual brackets with a gap reward monotone at fixed work |
| `film` | `FilmEnv` | `BinaryVerdictGrader` | Exact integer-conserved control of a discrete drop model with transactional `probe` lookahead |
| `residue_sign` | `ResidueSignEnv` | `BinaryVerdictGrader` | Exact Chinese Remainder Theorem (CRT) rational sum sign certification |
| `observation` | `ObservationEnv` | `BinaryVerdictGrader` | Exact stationary Markov-chain variance envelope certification |
| `barrier` | `BarrierEnv` | `BarrierWidthGrader` | Exact finite checks of moving-sphere cumulative barriers (the PDE enclosure assumes a continuum comparison theorem), task-bound receipts, metered startup probe |

## RLVR CLI, TRL & `verl` Integration

Export strictly disjoint `train`, `validation`, and `test` splits (TRL or `verl` JSONL with lossless base-10 string `u64` seeds and SHA-256 manifests), evaluate the held-out `test` split with explicit train/val exclusion, and replay-audit the ledger:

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

See `py/examples/rlvr_trl_verl_quickstart.py` and `py/examples/rlvr_benchmark.py` in the source distribution for full runnable demos.

## Core Simulation & Certificate Kernels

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

## Incompressible Flow

`navier.flow` binds the fast solver `navier::flow` for two and three dimensions, in SI units. Step reports measure discrete energy and scalar balances. They carry no continuum PDE certificate. In this one-metre square cavity the lid slides at 1 m/s.

```python
import math
import tempfile

from navier.flow import Flow, SampleTimes, Series

flow = Flow.lid_driven_cavity([64, 64], reynolds=1000)
with tempfile.TemporaryDirectory() as directory:
    series = Series(directory, "cavity")  # cavity.pvd, for ParaView
    times = SampleTimes(origin=0, interval=1, count=5)
    for second in times.run(flow, cfl=0.9):
        series.append(flow, {"pressure": flow.pressure()})

report = flow.step(cfl=0.9)
assert abs(report.energy.residual) < 1e-6 * report.energy.after

left = flow.velocity(0)
u, v = flow.cell_velocity(0), flow.cell_velocity(1)
assert left.shape == u.shape == v.shape == (64, 64)
assert left.face_axis == 0 and u.face_axis is None
assert left.positions(0)[0] == 0 and u.positions(0)[0] == 0.5 / 64
speed = [math.hypot(a, b) for a, b in zip(u.values(), v.values())]
assert max(speed) > 0
```

Each velocity component lives on a different set of faces. Use
`cell_velocity(axis)` to align components with pressure and temperature,
as ParaView does. Opposite faces can cancel, so use `flow.kinetic_energy`
for the original motion.

For Matplotlib, use `x, y = u.positions(0), u.positions(1)`. With NumPy,
`U = numpy.frombuffer(u.tobytes()).reshape(u.shape)` gives `U[i, j]` at
`(x[i], y[j])`. Form `V` the same way from `v`. The last index varies
fastest. Call `plt.quiver(x, y, U.T, V.T)` so rows in the plot follow y.

### Compare experiments

The [experiment guide](https://github.com/LupumLabs/marcellus/blob/main/navier/README.md#choose-an-experiment) pairs five
Python scripts with their Rust equivalents. Run a script from the repository
and redirect standard output to a file to keep its CSV.

Use these 2D constructors to compare grids while keeping the same physics.
Each returns a `Flow` at rest. Changing cell counts alone preserves the domain.

| Setup | Convention |
| --- | --- |
| `Flow.lid_driven_cavity([64, 64], reynolds=1000)` | Unit height and lid speed in a square. |
| `Flow.plane_poiseuille([64, 32], reynolds=100, aspect=2)` | Unit full gap and unit steady continuum centreline speed with periodic width 2. |
| `Flow.rayleigh_benard([64, 32], rayleigh=1e4, prandtl=0.71, aspect=2, perturbation=0.01)` | Free-fall units. A single cosine ripple spans the periodic width between hot and cold no-slip plates. Zero perturbation gives conduction. |

Run `python py/examples/cavity_centrelines.py` for both velocity
profiles in a lid-driven cavity at Re = 100. The
[two probes](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/cavity_centrelines.py) report `u(0.5, s)` and
`v(s, 0.5)` on a common set of stations after 15 time units. Compare
the 16 and 32 cell grids with the [reference data](https://github.com/LupumLabs/marcellus/blob/main/navier/tests/flow/cavity.rs).

Run `python py/examples/channel_refinement.py` from the repository with
Navier installed. The [experiment](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/channel_refinement.py)
compares a centreline probe with a line through every layer at Re = 10.
The centre speed stays near one, yet doubling the resolution cuts the
maximum profile error by a factor of four. Interpolation at the centre
cancels the grid offset halfway between the two middle layers.

Try `python py/examples/convection_onset.py` to compare a conducting
layer with a weakly perturbed one. At Ra = 2500, look at the kinetic
energy ratio between times 40 and 50. Rolls grow even when the Nusselt
number looks steady. The [script](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/convection_onset.py) leaves
the ratio blank for the unperturbed control. At Ra = 1600 the growth
reverses on refinement. Use more resolutions and longer runs to study
the transition.

The CSV reports the time mean of Nu over the last five observations
(eight free-fall times). Check `settled` before interpreting the mean.
It stays false if either signal still varies beyond its tolerance at
the time limit of 200.

### Branch a warm flow

To compare two interventions, run the common startup once. For example,
warm a channel, take `coasting = flow.fork()` and switch off the drive
with `coasting.set_force([0, 0])`. Advance both with the same `SampleTimes`.
The branch owns its fields, keeps the clock and starts on one thread.
Budget memory for a second flow. No setup callback runs again.

Run `python py/examples/channel_shutdown.py` for this
[paired experiment](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/channel_shutdown.py) on three grids.
The last column gives the mean speed of the steady continuum parabola
as it diffuses between stationary walls after shutdown.

### Customize a flow

For a custom experiment, pass a `Domain` to `Flow`.

- Initial velocities, bodies and scalars are functions of the position, with one argument per axis. For example, `Flow(..., velocity=lambda axis, x, y: ..., drags=[Body(80.0, lambda x, y: math.hypot(x - 4, y - 4) - 0.5)])`.
- `step_until(end, cfl=...)` takes one step of a run and returns its report, or `None` at the end. `run_until` goes all the way. On Python's main thread `Ctrl-C` stops it between two steps.
- `SampleTimes` yields `origin + k * interval` rounded once for each `k` from 1 through `count`. Reuse the grid after a restart. Its `run` method skips times through the current clock and advances the live flow before each yield. Save a snapshot before asking for the next time. Changing the grid can change solver steps and results.
- Steps release the GIL. No other thread can use the same `Flow` meanwhile.
- `flow.threads = 8` requests eight workers. With the same build, processor and time steps, changing the worker count preserves the result bit for bit.
- `Flow.save` and `Flow.load` keep the flow exactly. `load` takes the largest divergence that you accept from a file. Checkpoint v1 stores mixed walls, prescribed scalar fluxes and the sampled body force and scalar source, including fields of zeros. Worker counts, caller-supplied limits and Python callbacks stay local.
- Use `Series.in_new_directory(directory, stem)` for a fresh run. It refuses any existing directory. Use `Series(directory, stem)` to create a new index in an existing directory. Both reject a stem starting with `~nav` in any letter case.

### Forcing and heating

This channel has a stationary floor and a free-slip ceiling. The floor supplies one unit of scalar per area and second. A uniform sink removes the same amount over the channel height.

```python
from pathlib import Path
from tempfile import TemporaryDirectory

from navier.flow import Domain, Flow, Scalar

channel = Domain.half_channel([2.0, 1.0])
heat = Scalar(0.02, lambda x, y: 0.0, flux={(1, "lower"): 1.0}, source=lambda x, y: -1.0)
flow = Flow(channel, [32, 16], 0.02, scalar=heat,
            body_force=lambda axis, x, y: y if axis == 0 else 0.0)
ledger = flow.step(cfl=0.5).scalar
assert ledger.inflow == -ledger.source
assert abs(ledger.residual) < 1e-12

with TemporaryDirectory() as directory:
    path = Path(directory) / "heated.flow"
    flow.save(path)
    resumed = Flow.load(path, max_cells=flow.cell_count,
                        max_held=flow.held_face_count, max_divergence=1e-9)
    resumed.threads = 4
    for state in (flow, resumed):
        state.run_until(0.25, cfl=0.5)
    flow.save(path)
    expected = path.read_bytes()
    resumed.save(path)
    assert path.read_bytes() == expected
```

`held` and `flux` name disjoint walls. Positive flux points into the fluid, including at zero diffusivity. `scalar_flux(axis, side)` reports one wall. With internal heating, the two wall transfers can differ even in steady state.

Use `Domain.free_slip_channel(lengths)` for two free-slip walls. Between steps, `flow.set_scalar_side(1, "lower", ("flux", 0.25))` changes the prescribed influx. The same setter accepts `("held", value)` and `"insulated"`. Read the prescription with `scalar_side(axis, side)`. Use `set_buoyancy(per_unit)` to change the acceleration per unit of scalar.

`set_body_force` samples moving faces, and `set_scalar_source` samples cell centres. The callbacks run once per sample during attachment or replacement. A failed replacement keeps the existing field. `body_force(axis)` and `scalar_source()` return independent snapshots or `None`. Use `clear_body_force()` or `clear_scalar_source()` to remove a field. `set_force` changes only the uniform acceleration, and `set_wall_velocity(axis, side, velocity)` updates a no-slip wall.

Inspect the `flow.drag_count` bodies and other drags in attachment order. For drag `i`, `drag_face_count(i)` reports its size without copying data. `drag_faces(i)` returns a snapshot of `(axis, index, rate, target_velocity)` rows in component and grid order. For more than 65,536 faces, pass an explicit `max_faces`. Use `drag_force(i)` for the force per unit density exerted by the fluid.

### Sampling a flow

A `PointProbe` takes physical coordinates, including a domain endpoint. A `PlanarProfile` samples immediately and returns one value or component tuple per layer along its axis. Averages start empty and give equal weight to each observation. Sample at equal time intervals for a time average.

```python
from navier.flow import Domain, FieldAverager, Flow, LineProbe, PointProbe, ProfileAverager, Scalar, Trace

flow = Flow(Domain.channel([2, 1], speed=1), [32, 16], 0.05,
            scalar=Scalar(0.01, lambda x, y: y))
probe = PointProbe(flow, [1.0, 0.5])
line = LineProbe(flow, [1, 0], [1, 1], count=17)
profiles = ProfileAverager(flow, axis=1)
fields = FieldAverager(flow)
energy = Trace(capacity=4)
for time in flow.sample_every(0.125, count=energy.capacity, cfl=0.75):
    energy.record(time, flow.kinetic_energy)
    profiles.record_flow(flow)
    temperature = flow.scalar()
    assert temperature is not None
    fields.record(temperature)

sample = probe.sample_flow(flow)
assert sample.time == 0.5
assert flow.bulk_velocity()[0] > 0
dye = flow.scalar_statistics()
assert dye.minimum < dye.mean < dye.maximum
assert dye.variance > 0
speeds = [(y, s.velocity[0]) for (_, y), s in line.sample_flow(flow)]
assert speeds[8] == (0.5, sample.velocity[0])
assert len(profiles.mean_velocity()) == len(profiles.positions()) == 16
assert fields.rms().shape == flow.cells
assert not energy.is_steady(last=3, relative=1e-4)
assert energy.time_mean(last=4) > 0  # from t = 0.125 to t = 0.5
```

Use `flow.bulk_velocity()` for a mean over the whole domain.
`flow.scalar_statistics()` measures all cells at one time without
copying a grid. It returns `None` when there is no scalar. The
variance is the mean squared deviation from the spatial mean. Use
`minimum` and `maximum` to check for overshoot near a sharp front.

Run `python py/examples/tracer_mixing.py` to compare transport with
and without diffusion. The [dye wave](https://github.com/LupumLabs/marcellus/blob/main/navier/py/examples/tracer_mixing.py) passes
a stationary probe in both runs. At time 0.25 the point readings are
nearly the same. At time 1, compare the remaining variance with
`exp(-8π²κt)` for diffusivity `κ` and time `t`. Even at zero diffusivity,
time stepping can reduce the variance.

A `LineProbe` returns position and reading pairs along a straight segment.
The count includes both endpoints and ranges from 2 to 65,536. If two
positions would round to the same point, reduce the count. Use
`line.cells(flow.pressure())` for a pressure profile. Sampling at a wall
uses the nearest layer for a cell field, including temperature.

A `Trace` keeps finite measurements in time order. Iterate over it for plotting or use `energy[-1]` for the latest pair. `is_steady` returns `None` until the window fills, then tests whether its range is at most `absolute + relative * max(abs(value))`. Both tolerances default to zero. A steady signal can still miss motion between observations. For periodic signals, `energy.oscillation()` measures complete periods when they can be resolved.

Use `time_mean(last=k)` or `time_integral(last=k)` for unevenly spaced readings.
Each interval is weighted by elapsed time with linear interpolation.
For speed readings of 0, 2 and 8 at times 0, 1 and 4, the mean speed is
4 and the distance is 16. Record the initial state to include the first
interval. Choose `k` from 2 through the trace capacity. Both queries
return `None` until `k` readings are available.

`profiles.record_flow(flow)` computes a profile internally. `mean_variance_velocity()` averages spatial variances. `temporal_rms_velocity()` measures fluctuations of layer means over time. Only samples with a scalar contribute to scalar statistics. `PointProbe.cells` and `FieldAverager.record` accept cell-centred fields, including pressure and scalar snapshots. Wall velocities are part of the layout, so rebuild probes and statistics after changing them.

Both planar constructors refuse more than 32,768 layers by default. Set
`max_layers` explicitly for longer axes. Each layer holds several fixed-point
sums. Spatial variances and fluxes use centered products before division.
A variance can overflow or underflow even when its RMS is representable,
so use the RMS methods directly. A layout mismatch or an exhausted sample
counter raises `ValueError` before the averages change.

## Build & Test from Source

Requires Rust 1.98.0 (`RUSTUP_TOOLCHAIN=1.98.0` matches the bundled `THIRD-PARTY-NOTICES.txt`), a standard GIL build of CPython 3.10+, and `uv`. Run from `py/`:

```sh
uv run --no-editable --reinstall-package navier --with pytest pytest
```

To build and verify release distributions:

```sh
export RUSTUP_TOOLCHAIN=1.98.0
uv build --sdist --wheel --python 3.10 -C 'maturin.build-args=--compatibility pypi'
uv venv --python 3.10 .venv-dist
uv pip install --python .venv-dist/bin/python --no-index --find-links dist --only-binary navier navier==0.5.0
uv run --python .venv-dist/bin/python --with pytest --no-project pytest tests
uvx --from twine twine check --strict dist/*.tar.gz dist/*.whl
```

## Runtime Notes

- Imports in CPython subinterpreters raise `ImportError`, as do imports after restarting CPython in the same process once Navier's finalization guard has registered.
- `unit_sign` kernels and parallel RLVR batch verifiers execute on dedicated 2 MiB native worker stacks while releasing the GIL, preventing stack overflows when called from small-stack Python threads.

## Links & License

- Repository: [LupumLabs/marcellus](https://github.com/LupumLabs/marcellus)
- Rust API reference: [docs.rs/navier](https://docs.rs/navier/latest/navier/)
- Licensed under `AGPL-3.0-only` (see `LICENSE.txt` and `THIRD-PARTY-NOTICES.txt`).

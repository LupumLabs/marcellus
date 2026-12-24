# Navier

Navier is a Rust library for conservative transport, incompressible Stokes flow,
and physical simulations with discrete interventions. A simulation can evolve to
a horizon, choose an action from the state it reached, and continue from the
returned state. The owned workflows make the accepted state, resource accounting,
and committed history explicit.

## Choose a feature set

Add Navier as a dependency using your chosen registry version. The feature
table describes the package that ships this README, which requires Rust 1.98
or newer. Consult the API documentation for your selected release.
[Registry](https://crates.io/crates/navier) · [API documentation](https://docs.rs/navier/latest/navier/)

| Feature | Public entry points |
| --- | --- |
| `simulation` (default) | Periodic ring transport, Cartesian projection and Stokes stepping, dilute electrolytes, and owned hybrid episodes. Includes `maxwell` and `tube`. |
| `maxwell` | Low-induction face currents, Lorentz force, and Ohmic heating for supplied electric potentials, velocity, and magnetic induction. |
| `surface` | Bounded free-surface arithmetic, ray geometry, and the owned finite-slab producer. |
| `surface-response` | Alias for `surface`. |
| `periodic-reference` | Integer reference bounds for periodic transport endpoints. Includes `surface`. |
| `tube` | The `surface` API and rational checks for a specified linear free-surface error tube. |
| All configurations | `navier::film`, a bounded discrete drop model with caller-supplied ticks, rain, and pane geometry. |

With default features disabled, choose only the operators you need. The crate
uses `no_std` when `surface` is disabled. The `maxwell` API uses `alloc`.

With `simulation`, `hybrid::selection::Selector::new` takes `vav` 0.2 `record`
values, and `hybrid::selection::Continuation::SelectionRefused` carries a `vav`
0.2 `record::Error`. Callers that build these values with `vav` 0.1 must move
to `vav` 0.2. Its `boolean::Program::parse` refuses inner attributes, attribute
values other than one literal, and `fn f<>`, all of which the syn parse of 0.1
admitted: write `#[doc = "ab"]`, not `#[doc = concat!("a", "b")]`. Depth 32
replaces the 64 operator allowance for a single function. The `vav` 0.2.0
changelog lists the remaining changes.

## Evolve a periodic ring

With `simulation` enabled, give `PeriodicTransport` a cell count, a length in
metres, a diffusivity in square metres per second, and a velocity in metres per
second. The input holds one amount per equal-volume cell.

```rust
use navier::periodic::PeriodicTransport;

fn main() -> Result<(), navier::NumericalError> {
    let transport = PeriodicTransport::new(8, 1.0, 0.01, 0.2)?;
    let amounts = [1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0];
    let next = transport.evolve(&amounts, 0.1)?;
    assert!((next.iter().sum::<f64>() - 1.0).abs() < 1e-12);
    Ok(())
}
```

The FFT evaluates the exponential of the discrete finite-volume generator.
That generator conserves total amount in exact arithmetic. The example checks the
computed floating-point total.

## Examples in the package

Run these commands from the unpacked crate directory. Cargo resolves Stokes
0.2, Minerva, and Vav from crates.io for the package lockfile.

```sh
cargo run --example owned_episode
cargo run --example periodic_stokes3
cargo run --no-default-features --features maxwell --example periodic_damping
```

- `owned_episode` releases material through an audited Petri action and continues
  from the returned owner. Its traces exercise committed histories, refusal, and
  cancellation.
- `periodic_stokes3` evolves staggered face velocities on a periodic grid with
  prescribed forcing. Its default run uses backward Euler and creates
  `periodic-stokes3.csv` with momentum, divergence, and work diagnostics.
  Choose an unused filename for a repeat run.
- `periodic_damping` computes currents and the associated force and heating with
  the electromagnetic operator alone.

## Numerical scope

The flow APIs cover linear Stokes stepping and selected nonlinear momentum
transport on periodic grids and no-slip channels. Cartesian projection and
viscosity are available as separate operators. The electrolyte and suspension
models have their own assumptions about material and carrier flow. Prepared
operations bind the candidate to its source and publish through the owner's
checked transition. Each operation's return contract specifies the accepted
state and the work it charges on refusal or cancellation.

Native diagnostics report on the executed step. Certificate APIs state the
discrete or continuum model and the inputs their bounds require.

## RLVR environments and Python toolkit

The workspace crate `crates/navier-env` wraps Navier's exact checkers as six
work-metered, forkable RLVR environments (`unit_sign`, `action`, `film`,
`residue_sign`, `observation`, and moving-sphere PDE `barrier`) with canonical
task-ID binding, disjoint `split_seed` streams within each domain's injective
index range, pure reward graders, and parallel batch verifiers. See
[`navier-env`](https://crates.io/crates/navier-env) for the Rust protocol and
[`navier` on PyPI](https://pypi.org/project/navier/) for the GIL-free Python
bindings, canonical task deduplication and cross-split exclusion, TRL/`verl`
reward adapters, atomic dataset exporter, zero-trust JSONL trajectory auditor,
and `python -m navier.rlvr` CLI.

The packages carry different scopes:

| Package | Release | Contents |
| --- | --- | --- |
| Rust: `navier`, `navier-env` | 0.4.x, 0.1.x | The library and the six RLVR environments. |
| Python: `navier` | 0.4.x | Core simulation and certificate kernels, and the six-domain RLVR suite as `navier.rlvr`. |
| Node.js: `navier` | 0.3.0 | Core simulation and certificate kernels only. |

Navier is licensed under the GNU Affero General Public License, version 3 only.
